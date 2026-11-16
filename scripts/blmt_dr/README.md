# BLMT d_ℓ(r) investigation (2026-11-15/16)

Counterexamples to the conjecture d_ℓ(r) = 0 (ℓ ≥ r+5) of Belmont–Lee–Musat–Trebat-Leder
(arXiv 1510.01202, Monatsh. Math. 2014). Research material, not refereed.

- **Lean (kernel-checked, standard axioms only, no `native_decide`):** `RamanujanTau/BLMT/Main.lean` —
  `blmt_2_19`, `blmt_4_17` (L_r(1) ∉ Λ^odd(r,3)), `*_not_bijOn`, `*_partition_b1`, and
  `BLMT.Lr_eq_partition` (BLMT Lemma 2.1). With BLMT Thm 5.1(2) (b_ℓ(r,1) ≤ 2d_ℓ(r)+1) this gives
  d₁₉(2) ≥ 1 and d₁₇(4) ≥ 1. Precisely: Lean proves Λ^odd(r,1) ≠ Λ^odd(r,3); Theorem 5.1(2) is
  not formalized, so the formal content is "either the conjecture or BLMT Thm 5.1(2) is false".
  (2,19) and (2,23) have stable rank r_ℓ(r) = 1 with ℓ ≤ 29, so they also contradict BLMT's Remark 1
  after Thm 1.1 ("when ℓ ≤ 29 and r_ℓ(r) = 1 we compute d_ℓ(r) = 0"). (2,7), (2,11) fail too
  (stable rank 0, A₁ ≠ 0), but are outside that remark. Lean definitions match BLMT (2.2), (2.3),
  (2.7), (1.4); the argument does not use the X/Y convention of their §5, whose prose swaps X and Y. Not yet imported by the root `RamanujanTau.lean`; compile with
  `lake env lean` per file (Chain, CertLib, Cert2_19, Cert4_17, Partition, Main).
- **Independent check:** `raw_partition_check.py` (raw p_r(n) mod ℓ, no modular forms).
- **Computation of d_ℓ(r):** `dlr.py`, logs `dlr_r*.log`; certificate generator `gen_blmt_cert.py`.
- **Drafts:** `cm/EVEN_R_CM.md` (even r; r = 2 paper proof), `oddr/ODD_R_PROOF.md` (odd r, conditional).
  Known gap: the "kernel only in T'_r" case — (22,41) has d = 1 but (20,101) has d = 0.
