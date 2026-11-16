# BLMT d_ℓ(r) investigation (2026-11-15/16)

Counterexamples to the conjecture d_ℓ(r) = 0 (ℓ ≥ r+5) of Belmont–Lee–Musat–Trebat-Leder
(arXiv 1510.01202, Monatsh. Math. 2014). Research material, not refereed.

- **Lean (kernel-checked, standard axioms only, no `native_decide`):** `RamanujanTau/BLMT/Main.lean` —
  `blmt_2_19`, `blmt_4_17` (L_r(1) ∉ Λ^odd(r,3)), `*_not_bijOn`, `*_partition_b1`, and
  `BLMT.Lr_eq_partition` (BLMT Lemma 2.1). With BLMT Thm 5.1(2) (b_ℓ(r,1) ≤ 2d_ℓ(r)+1) this gives
  d₁₉(2) ≥ 1 and d₁₇(4) ≥ 1. Not yet imported by the root `RamanujanTau.lean`; compile with
  `lake env lean` per file (Chain, CertLib, Cert2_19, Cert4_17, Partition, Main).
- **Independent check:** `raw_partition_check.py` (raw p_r(n) mod ℓ, no modular forms).
- **Computation of d_ℓ(r):** `dlr.py`, logs `dlr_r*.log`; certificate generator `gen_blmt_cert.py`.
- **Drafts:** `cm/EVEN_R_CM.md` (even r; r = 2 paper proof), `oddr/ODD_R_PROOF.md` (odd r, conditional).
  Known gap: the "kernel only in T'_r" case — (22,41) has d = 1 but (20,101) has d = 0.
