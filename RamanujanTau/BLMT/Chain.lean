import RamanujanTau.FiniteArithmetic.ModularCertificate

/-!
# The Belmont–Lee–Musat–Trebat-Leder chain for `r`-colored partitions

Belmont, Lee, Musat, Trebat-Leder, *ℓ-adic properties of partition functions* (arXiv 1510.01202), §2:

* `Φ = η(ℓ²z)/η(z) = q^δ (q^{ℓ²};q^{ℓ²})_∞/(q;q)_∞`, `δ = (ℓ²−1)/24` (this is `BoylanWebb.Φ`);
* `D_r f = U_ℓ(Φ^r f)`;
* `L_r(0) = 1`, `L_r(b) = U_ℓ(L_r(b−1))` for `b` even and `L_r(b) = D_r(L_r(b−1))` for `b` odd;
* `Λ^odd(r,b,1)` = the `𝔽_ℓ`-span of `{L_r(β) mod ℓ : β ≥ b odd}`.

For `r = 1` this is Boylan–Webb's `L` (`Lr_one`).

The reduction mod `ℓ` is `Ψ ℓ = BoylanWebb.Ψ ℓ`. Mod `ℓ`, `Φ^r ≡ Δ^{rδ}` (Frobenius), and writing
`rδ = ℓ s + t`, `Δ^{rδ} ≡ Δ(q^ℓ)^s Δ^t`, so
  `D_r f ≡ Δ^s · U_ℓ(Δ^t f)   (mod ℓ)`                       (`Dbar_eq`).
`chain` turns five `U`-congruences (certified per case by Sturm's bound) into
  `L_r(1) ≡ Δ^s h₁`,  `L_r(2k+3) ≡ c^k Δ^s h₃   (mod ℓ)`,
and `not_mem_of_chain` reduces `L_r(1) ∉ Λ^odd(r,3,1)` to a nonzero 2×2 minor.
-/

set_option autoImplicit false

namespace BLMT
open PowerSeries BoylanWebb MockTheta5.JTP
open RankProof (Ea Ea_X)

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- BLMT's `D_r f = U_ℓ(Φ^r f)`. -/
noncomputable def Dr (r : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ := U ℓ (Φ ℓ ^ r * f)

/-- BLMT's `L_r(b)`: `L_r(0) = 1`, `L_r(b) = U_ℓ(L_r(b−1))` (`b` even), `D_r(L_r(b−1))` (`b` odd). -/
noncomputable def Lr (r : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | b + 1 => if Even (b + 1) then U ℓ (Lr r b) else Dr ℓ r (Lr r b)

/-- BLMT's `Λ^odd(r,b,1)`: the `𝔽_ℓ`-span of `L_r(β) mod ℓ`, `β ≥ b` odd. -/
noncomputable def LamOdd (r b : ℕ) : Submodule (ZMod ℓ) (PowerSeries (ZMod ℓ)) :=
  Submodule.span (ZMod ℓ) {g | ∃ β : ℕ, b ≤ β ∧ Odd β ∧ g = Ψ ℓ (Lr ℓ r β)}

/-- `U_ℓ` on `𝔽_ℓ⟦q⟧`, as a linear map. -/
noncomputable def Ubar : Module.End (ZMod ℓ) (PowerSeries (ZMod ℓ)) where
  toFun f := U ℓ f
  map_add' f g := U_add ℓ f g
  map_smul' c f := by simp only [RingHom.id_apply, smul_eq_C_mul]; exact U_C_mul ℓ c f

/-- `D_r` mod `ℓ`, as a linear map: `f ↦ U_ℓ((Φ^r mod ℓ)·f)`. -/
noncomputable def Dbar (r : ℕ) : Module.End (ZMod ℓ) (PowerSeries (ZMod ℓ)) where
  toFun f := U ℓ (Ψ ℓ (Φ ℓ ^ r) * f)
  map_add' f g := by simp only [mul_add]; exact U_add ℓ _ _
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul]; rw [mul_left_comm]; exact U_C_mul ℓ c _

/-- BLMT's `X = D_r ∘ U_ℓ` mod `ℓ` (it maps `L_r(β) ↦ L_r(β+2)` for odd `β`). -/
noncomputable def Xbar (r : ℕ) : Module.End (ZMod ℓ) (PowerSeries (ZMod ℓ)) := Dbar ℓ r ∘ₗ Ubar ℓ

lemma Lr_succ_even (r b : ℕ) (hb : Even (b + 1)) : Lr ℓ r (b + 1) = U ℓ (Lr ℓ r b) := by
  rw [Lr, if_pos hb]

lemma Lr_succ_odd (r b : ℕ) (hb : ¬ Even (b + 1)) : Lr ℓ r (b + 1) = Dr ℓ r (Lr ℓ r b) := by
  rw [Lr, if_neg hb]

/-- For `r = 1`, `L_r` is Boylan–Webb's `L`. -/
theorem Lr_one (b : ℕ) : Lr ℓ 1 b = L ℓ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [L_succ, T, Lr]
    by_cases hb : Even b
    · rw [if_pos hb, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr hb), Dr, pow_one, ih]
    · rw [if_neg hb, if_pos (by rw [Nat.even_add_one]; exact hb), ih]

lemma Ψ_Lr_even (r b : ℕ) (hb : Even (b + 1)) : Ψ ℓ (Lr ℓ r (b + 1)) = Ubar ℓ (Ψ ℓ (Lr ℓ r b)) := by
  rw [Lr_succ_even ℓ r b hb, map_U]; rfl

lemma Ψ_Lr_odd (r b : ℕ) (hb : ¬ Even (b + 1)) :
    Ψ ℓ (Lr ℓ r (b + 1)) = Dbar ℓ r (Ψ ℓ (Lr ℓ r b)) := by
  rw [Lr_succ_odd ℓ r b hb, Dr, map_U, map_mul]; rfl

/-- `L_r(2k+3) ≡ X(L_r(2k+1)) (mod ℓ)`. -/
lemma Ψ_Lr_X (r k : ℕ) : Ψ ℓ (Lr ℓ r (2 * k + 3)) = Xbar ℓ r (Ψ ℓ (Lr ℓ r (2 * k + 1))) := by
  rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, Ψ_Lr_odd ℓ r _ (by
      rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring]; exact not_even_2b1 _),
    show 2 * k + 2 = (2 * k + 1) + 1 by ring, Ψ_Lr_even ℓ r _ ⟨k + 1, by ring⟩]
  rfl

/-! ## Frobenius: `D_r f ≡ Δ^s U(Δ^t f)` -/

lemma Ea_congr {a b : ℕ} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) (f : PowerSeries ℤ) :
    Ea a ha f = Ea b hb f := by subst h; rfl

/-- `Δ^ℓ ≡ Δ(q^ℓ) (mod ℓ)`. -/
lemma frob_Dz : Ψ ℓ Dz ^ ℓ = Ψ ℓ (Ea ℓ (hℓ0 ℓ) Dz) := by
  have hF := TauCong.frob_qfacInf ℓ 1
  rw [Ea_congr (pow_one ℓ) _ (hℓ0 ℓ)] at hF
  change (Ψ ℓ qfacInf) ^ (ℓ ^ 1) = Ψ ℓ (Ea ℓ _ qfacInf) at hF
  rw [pow_one] at hF
  simp only [Dz, map_mul, map_pow, Ea_X]
  rw [← hF]; ring

lemma Ψ_surj (F : PowerSeries (ZMod ℓ)) : ∃ G : PowerSeries ℤ, Ψ ℓ G = F := by
  refine ⟨PowerSeries.mk fun n => ((coeff n F).val : ℤ), ?_⟩
  ext n
  simp [PowerSeries.coeff_map]

/-- `U_ℓ(g(q^ℓ)·F) ≡ g·U_ℓ(F)` over `𝔽_ℓ`. -/
lemma U_Ea_mul_bar (g : PowerSeries ℤ) (F : PowerSeries (ZMod ℓ)) :
    U ℓ (Ψ ℓ (Ea ℓ (hℓ0 ℓ) g) * F) = Ψ ℓ g * U ℓ F := by
  obtain ⟨G, rfl⟩ := Ψ_surj ℓ F
  rw [← map_mul, ← map_U, U_Ea_mul, map_mul, map_U]

/-- `Φ^r ≡ Δ^{rδ} (mod ℓ)`. -/
lemma Ψ_Φ_pow (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r : ℕ) : Ψ ℓ (Φ ℓ ^ r) = Ψ ℓ (Dz ^ (r * δ ℓ)) := by
  rw [map_pow, Ψ_Φ ℓ h24, ← map_pow, ← pow_mul, mul_comm]

/-- **`D_r f ≡ Δ^s U_ℓ(Δ^t f) (mod ℓ)`** when `rδ = ℓs + t`. -/
theorem Dbar_eq (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r s t : ℕ) (hst : r * δ ℓ = ℓ * s + t)
    (F : PowerSeries (ZMod ℓ)) : Dbar ℓ r F = Ψ ℓ (Dz ^ s) * U ℓ (Ψ ℓ (Dz ^ t) * F) := by
  change U ℓ (Ψ ℓ (Φ ℓ ^ r) * F) = _
  have hE : Ψ ℓ (Dz ^ (ℓ * s)) = Ψ ℓ (Ea ℓ (hℓ0 ℓ) (Dz ^ s)) := by
    rw [map_pow (Ea ℓ _), map_pow, map_pow, ← frob_Dz, ← pow_mul]
  rw [Ψ_Φ_pow ℓ h24, hst, pow_add, map_mul, hE, mul_assoc, U_Ea_mul_bar]

/-! ## The chain from five congruences -/

/-- **The `r`-colored chain mod `ℓ`.** Given (mod `ℓ`)
`U(Δ^t) = h₁`, `U(Δ^s h₁) = g₂`, `U(Δ^t g₂) = h₃`, `U(Δ^s h₃) = g₄`, `U(Δ^t g₄) = c h₃`,
one has `L_r(1) ≡ Δ^s h₁` and `L_r(2k+3) ≡ c^k Δ^s h₃` for every `k`. -/
theorem chain (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r s t : ℕ) (hst : r * δ ℓ = ℓ * s + t)
    (h1 g2 h3 g4 : PowerSeries ℤ) (c : ZMod ℓ)
    (E1 : U ℓ (Ψ ℓ (Dz ^ t)) = Ψ ℓ h1) (E2 : U ℓ (Ψ ℓ (Dz ^ s * h1)) = Ψ ℓ g2)
    (E3 : U ℓ (Ψ ℓ (Dz ^ t * g2)) = Ψ ℓ h3) (E4 : U ℓ (Ψ ℓ (Dz ^ s * h3)) = Ψ ℓ g4)
    (E5 : U ℓ (Ψ ℓ (Dz ^ t * g4)) = C c * Ψ ℓ h3) :
    Ψ ℓ (Lr ℓ r 1) = Ψ ℓ (Dz ^ s * h1) ∧
      ∀ k : ℕ, Ψ ℓ (Lr ℓ r (2 * k + 3)) = C (c ^ k) * Ψ ℓ (Dz ^ s * h3) := by
  have hL1 : Ψ ℓ (Lr ℓ r 1) = Ψ ℓ (Dz ^ s * h1) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Ψ_Lr_odd ℓ r 0 (by decide), Dbar_eq ℓ h24 r s t hst,
      show Lr ℓ r 0 = 1 from rfl, map_one, mul_one, E1, map_mul]
  have hX3 : Xbar ℓ r (Ψ ℓ (Dz ^ s * h1)) = Ψ ℓ (Dz ^ s * h3) := by
    rw [Xbar, LinearMap.comp_apply]
    change Dbar ℓ r (U ℓ (Ψ ℓ (Dz ^ s * h1))) = _
    rw [E2, Dbar_eq ℓ h24 r s t hst, ← map_mul, E3, map_mul]
  have hX5 : Xbar ℓ r (Ψ ℓ (Dz ^ s * h3)) = C c * Ψ ℓ (Dz ^ s * h3) := by
    rw [Xbar, LinearMap.comp_apply]
    change Dbar ℓ r (U ℓ (Ψ ℓ (Dz ^ s * h3))) = _
    rw [E4, Dbar_eq ℓ h24 r s t hst, ← map_mul, E5, map_mul]; ring
  refine ⟨hL1, fun k => ?_⟩
  induction k with
  | zero => rw [Ψ_Lr_X ℓ r 0, show 2 * 0 + 1 = 1 from rfl, hL1, hX3, pow_zero, map_one, one_mul]
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = 2 * (k + 1) + 1 + 2 from rfl, show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
      show 2 * k + 3 + 2 = 2 * (k + 1) + 3 by ring, Ψ_Lr_X ℓ r (k + 1),
      show 2 * (k + 1) + 1 = 2 * k + 3 by ring, ih, ← smul_eq_C_mul, map_smul, hX5, smul_eq_C_mul,
      ← mul_assoc, ← map_mul, pow_succ]

/-- Under the chain, `Λ^odd(r,3,1) ⊆ 𝔽_ℓ · (Δ^s h₃ mod ℓ)`. -/
theorem LamOdd_three_le (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r s t : ℕ) (hst : r * δ ℓ = ℓ * s + t)
    (h1 g2 h3 g4 : PowerSeries ℤ) (c : ZMod ℓ)
    (E1 : U ℓ (Ψ ℓ (Dz ^ t)) = Ψ ℓ h1) (E2 : U ℓ (Ψ ℓ (Dz ^ s * h1)) = Ψ ℓ g2)
    (E3 : U ℓ (Ψ ℓ (Dz ^ t * g2)) = Ψ ℓ h3) (E4 : U ℓ (Ψ ℓ (Dz ^ s * h3)) = Ψ ℓ g4)
    (E5 : U ℓ (Ψ ℓ (Dz ^ t * g4)) = C c * Ψ ℓ h3) :
    LamOdd ℓ r 3 ≤ Submodule.span (ZMod ℓ) {Ψ ℓ (Dz ^ s * h3)} := by
  have H := (chain ℓ h24 r s t hst h1 g2 h3 g4 c E1 E2 E3 E4 E5).2
  rw [LamOdd, Submodule.span_le]
  rintro g ⟨β, hβ, ⟨j, rfl⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, H k, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `F ∉ 𝔽_ℓ·G` from a nonzero `2×2` minor. -/
lemma not_mem_span_of_minor (F G : PowerSeries (ZMod ℓ)) (n₁ n₂ : ℕ)
    (hm : coeff n₁ F * coeff n₂ G - coeff n₂ F * coeff n₁ G ≠ 0) :
    F ∉ Submodule.span (ZMod ℓ) {G} := by
  intro h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
  apply hm
  simp only [smul_eq_C_mul, coeff_C_mul]
  ring

/-- **`L_r(1) ∉ Λ^odd(r,3,1)`** from the chain and a nonzero minor of `Δ^s h₁`, `Δ^s h₃`. -/
theorem not_mem_of_chain (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r s t : ℕ) (hst : r * δ ℓ = ℓ * s + t)
    (h1 g2 h3 g4 : PowerSeries ℤ) (c : ZMod ℓ)
    (E1 : U ℓ (Ψ ℓ (Dz ^ t)) = Ψ ℓ h1) (E2 : U ℓ (Ψ ℓ (Dz ^ s * h1)) = Ψ ℓ g2)
    (E3 : U ℓ (Ψ ℓ (Dz ^ t * g2)) = Ψ ℓ h3) (E4 : U ℓ (Ψ ℓ (Dz ^ s * h3)) = Ψ ℓ g4)
    (E5 : U ℓ (Ψ ℓ (Dz ^ t * g4)) = C c * Ψ ℓ h3) (n₁ n₂ : ℕ)
    (hm : coeff n₁ (Ψ ℓ (Dz ^ s * h1)) * coeff n₂ (Ψ ℓ (Dz ^ s * h3)) -
      coeff n₂ (Ψ ℓ (Dz ^ s * h1)) * coeff n₁ (Ψ ℓ (Dz ^ s * h3)) ≠ 0) :
    Ψ ℓ (Lr ℓ r 1) ∉ LamOdd ℓ r 3 := by
  rw [(chain ℓ h24 r s t hst h1 g2 h3 g4 c E1 E2 E3 E4 E5).1]
  exact fun h => not_mem_span_of_minor ℓ _ _ n₁ n₂ hm
    (LamOdd_three_le ℓ h24 r s t hst h1 g2 h3 g4 c E1 E2 E3 E4 E5 h)

/-- **`X : Λ^odd(r,1,1) → Λ^odd(r,3,1)` is not a bijection**, i.e. `b = 1` is not a stabilization
index (so BLMT's `b_ℓ(r,1) ≥ 3`). -/
theorem not_bijOn_of_chain (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r s t : ℕ) (hst : r * δ ℓ = ℓ * s + t)
    (h1 g2 h3 g4 : PowerSeries ℤ) (c : ZMod ℓ)
    (E1 : U ℓ (Ψ ℓ (Dz ^ t)) = Ψ ℓ h1) (E2 : U ℓ (Ψ ℓ (Dz ^ s * h1)) = Ψ ℓ g2)
    (E3 : U ℓ (Ψ ℓ (Dz ^ t * g2)) = Ψ ℓ h3) (E4 : U ℓ (Ψ ℓ (Dz ^ s * h3)) = Ψ ℓ g4)
    (E5 : U ℓ (Ψ ℓ (Dz ^ t * g4)) = C c * Ψ ℓ h3) (hc : c ≠ 0) (n₁ n₂ : ℕ)
    (hm : coeff n₁ (Ψ ℓ (Dz ^ s * h1)) * coeff n₂ (Ψ ℓ (Dz ^ s * h3)) -
      coeff n₂ (Ψ ℓ (Dz ^ s * h1)) * coeff n₁ (Ψ ℓ (Dz ^ s * h3)) ≠ 0) :
    ¬ Set.BijOn (Xbar ℓ r) (LamOdd ℓ r 1) (LamOdd ℓ r 3) := by
  have H := chain ℓ h24 r s t hst h1 g2 h3 g4 c E1 E2 E3 E4 E5
  have hnm := not_mem_of_chain ℓ h24 r s t hst h1 g2 h3 g4 c E1 E2 E3 E4 E5 n₁ n₂ hm
  set G := Ψ ℓ (Dz ^ s * h3)
  have hL3 : Ψ ℓ (Lr ℓ r 3) = G := by simpa using H.2 0
  have hL5 : Ψ ℓ (Lr ℓ r 5) = c • G := by simpa [smul_eq_C_mul] using H.2 1
  have hX1 : Xbar ℓ r (Ψ ℓ (Lr ℓ r 1)) = G := by rw [← hL3]; exact (Ψ_Lr_X ℓ r 0).symm
  have hX3 : Xbar ℓ r (Ψ ℓ (Lr ℓ r 3)) = c • G := by rw [← hL5]; exact (Ψ_Lr_X ℓ r 1).symm
  have m1 : Ψ ℓ (Lr ℓ r 1) ∈ LamOdd ℓ r 1 := Submodule.subset_span ⟨1, le_rfl, odd_one, rfl⟩
  have m3 : Ψ ℓ (Lr ℓ r 3) ∈ LamOdd ℓ r 1 := Submodule.subset_span ⟨3, by norm_num, by decide, rfl⟩
  intro hB
  have hinj := hB.injOn (Submodule.smul_mem _ c⁻¹ m3) m1 (by
    rw [map_smul, hX3, hX1, smul_smul, inv_mul_cancel₀ hc, one_smul])
  apply hnm
  rw [← hinj, hL3]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, le_rfl, by decide, hL3.symm⟩)

end BLMT
