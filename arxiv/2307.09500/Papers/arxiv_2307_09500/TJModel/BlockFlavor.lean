module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.TJModel.Casimir


/-!
# Block Flavor Algebra, Weight Projectors, and Casimir Commutation

This module develops the block `𝔰𝔩_N` flavor algebra `blockFlavorOp` (`E_B(a, b)`), proves its
commutation with `blockCasimirOp gen B`, and establishes the block weight decomposition
(`blockWeight`, `weightProj`) on the `(N + 1)`-occupied block subspace `fullBlockSubspace V N B`.

## Main declarations

* `blockFlavorOp`, `blockFlavorOp_def`: block flavor transfer operator `E_B(a, b)`.
* `IsBlockFundRep`, `isBlockFundRep_def`, `isBlockFundRep_iff`: fundamental-rep predicate.
* `fullBlockSubspace`, `fullBlockSubspace_def`: span of `(N + 1)`-occupied configurations on `B`.
* `blockFlavorOp_comm`, `fockInner_blockFlavorOp`, `fockInner_blockCasimirOp_symm`,
  `blockCasimirOp_eq_blockFlavorOp`, `blockCasimirOp_comm_blockFlavorOp`: block `𝔰𝔩_N` identities.
* `blockWeight`, `weightProj`, `weightProj_fockBasis`, `exists_nonzero_weightProj`: block weights.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`),
  Appendix  (Eq. (19), lines 512–525) and Section
  (Eqs. (17)–(20)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

section AppendixCBounds

variable {V : Type*} {N : ℕ}

/-- Block flavor transfer operator `E_B(a, b) = ∑_{i ∈ B} c†_{i,a} c_{i,b}` acting on `B`. -/
@[expose] noncomputable def blockFlavorOp [DecidableEq V] (B : Finset V) (a b : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  ∑ i ∈ B, createOp i a ∘ₗ annihilateOp i b

/-- Definitional expansion of `blockFlavorOp`. -/
theorem blockFlavorOp_def [DecidableEq V] (B : Finset V) (a b : Fin N) :
    blockFlavorOp (V := V) B a b = ∑ i ∈ B, createOp i a ∘ₗ annihilateOp i b := rfl

/-- Predicate characterizing an `SU(N)` fundamental-representation state on an `(N + 1)`-site
block `B`: an eigenstate of `(∑_{i ∈ B} λ_i)^2` with Casimir eigenvalue `(N^2 - 1) / (2N)`. -/
@[expose] def IsBlockFundRep [DecidableEq V] (gen : SUNGenerators N) (B : Finset V)
    (ψ : FockSpace V N) : Prop :=
  blockCasimirOp gen B ψ = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ψ

/-- Definitional expansion of `IsBlockFundRep`. -/
theorem isBlockFundRep_def [DecidableEq V] (gen : SUNGenerators N) (B : Finset V)
    (ψ : FockSpace V N) :
    IsBlockFundRep gen B ψ ↔
      blockCasimirOp gen B ψ = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ψ := Iff.rfl

/-- Characterization of `IsBlockFundRep`. -/
@[simp]
theorem isBlockFundRep_iff [DecidableEq V] {gen : SUNGenerators N} {B : Finset V}
    {ψ : FockSpace V N} :
    IsBlockFundRep gen B ψ ↔
      blockCasimirOp gen B ψ = (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • ψ := Iff.rfl

private lemma createOp_annihilateOp_comm_diff_site [DecidableEq V] {i j : V} (hij : i ≠ j)
    (a b c d : Fin N) (ψ : FockSpace V N) :
    createOp i a (annihilateOp i b (createOp j c (annihilateOp j d ψ))) =
      createOp j c (annihilateOp j d (createOp i a (annihilateOp i b ψ))) := by
  have h2 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm i j b d) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h2
  have h3 := LinearMap.congr_fun (createOp_comp_createOp_anticomm i j a c)
    (annihilateOp j d (annihilateOp i b ψ))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h3
  rw [annihilateOp_createOp_of_ne (by simp [hij]), map_neg,
    eq_neg_of_add_eq_zero_left h2, map_neg, map_neg, neg_neg,
    eq_neg_of_add_eq_zero_left h3, annihilateOp_createOp_of_ne (by simp [hij.symm]),
    map_neg]

private lemma createOp_annihilateOp_commutator_same_site [DecidableEq V] (i : V)
    (a b c d : Fin N) (ψ : FockSpace V N) :
    createOp i a (annihilateOp i b (createOp i c (annihilateOp i d ψ))) -
      createOp i c (annihilateOp i d (createOp i a (annihilateOp i b ψ))) =
      (if b = c then createOp i a (annihilateOp i d ψ) else 0) -
        (if d = a then createOp i c (annihilateOp i b ψ) else 0) := by
  have h3 := LinearMap.congr_fun (createOp_comp_createOp_anticomm i i a c)
    (annihilateOp i d (annihilateOp i b ψ))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h3
  have h4 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm i i b d) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h4
  have hswap : createOp i a (createOp i c (annihilateOp i b (annihilateOp i d ψ))) =
      createOp i c (createOp i a (annihilateOp i d (annihilateOp i b ψ))) := by
    rw [eq_neg_of_add_eq_zero_left h4, map_neg, map_neg, eq_neg_of_add_eq_zero_left h3, neg_neg]
  by_cases hbc : b = c <;> by_cases hda : d = a
  · subst hbc hda
    rw [ite_eq_left rfl, ite_eq_left rfl, annihilateOp_createOp_self, map_sub,
      annihilateOp_createOp_self, map_sub, hswap]
    abel
  · subst hbc
    rw [ite_eq_left rfl, ite_eq_right hda, sub_zero, annihilateOp_createOp_self, map_sub,
      annihilateOp_createOp_of_ne (by simp [hda]), map_neg, hswap]
    abel
  · subst hda
    rw [ite_eq_right hbc, ite_eq_left rfl, zero_sub,
      annihilateOp_createOp_of_ne (by simp [hbc]), map_neg, annihilateOp_createOp_self,
      map_sub, hswap]
    abel
  · rw [ite_eq_right hbc, ite_eq_right hda, sub_zero,
      annihilateOp_createOp_of_ne (by simp [hbc]), map_neg,
      annihilateOp_createOp_of_ne (by simp [hda]), map_neg, hswap, sub_self]

/-- Commutator `[E_B(a, b), E_B(c, d)] = δ_{bc} E_B(a, d) - δ_{da} E_B(c, b)`. -/
theorem blockFlavorOp_comm [DecidableEq V] (B : Finset V) (a b c d : Fin N) (ψ : FockSpace V N) :
    blockFlavorOp B a b (blockFlavorOp B c d ψ) -
      blockFlavorOp B c d (blockFlavorOp B a b ψ) =
      (if b = c then blockFlavorOp B a d ψ else 0) -
        (if d = a then blockFlavorOp B c b ψ else 0) := by
  dsimp only [blockFlavorOp]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  conv_lhs =>
    arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hdiag : ∀ i ∈ B,
      (∑ j ∈ B, (createOp i a (annihilateOp i b (createOp j c (annihilateOp j d ψ))) -
        createOp j c (annihilateOp j d (createOp i a (annihilateOp i b ψ))))) =
      (if b = c then createOp i a (annihilateOp i d ψ) else 0) -
        (if d = a then createOp i c (annihilateOp i b ψ) else 0) := fun i hi ↦ by
    rw [← Finset.add_sum_erase B _ hi]
    have hzero : (∑ j ∈ B.erase i,
        (createOp i a (annihilateOp i b (createOp j c (annihilateOp j d ψ))) -
         createOp j c (annihilateOp j d (createOp i a (annihilateOp i b ψ))))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [createOp_annihilateOp_comm_diff_site (Finset.mem_erase.mp hj).1.symm, sub_self]
    rw [hzero, add_zero, createOp_annihilateOp_commutator_same_site]
  conv_lhs =>
    arg 2; ext i
    rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_sub_distrib]
  split_ifs <;> simp

/-- `blockFlavorOp B a b` and `blockFlavorOp B b a` are mutual adjoints under `fockInner`. -/
theorem fockInner_blockFlavorOp [Fintype V] [LinearOrder V] (B : Finset V) (a b : Fin N)
    (ψ φ : FockSpace V N) :
    fockInner (blockFlavorOp B a b ψ) φ = fockInner ψ (blockFlavorOp B b a φ) := by
  dsimp only [blockFlavorOp]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rw [fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fockInner_createOp, fockInner_symm (annihilateOp i b ψ),
    ← fockInner_createOp i b (annihilateOp i a φ) ψ, fockInner_symm]

/-- Self-adjointness of `blockCasimirOp gen B` under `fockInner`. -/
theorem fockInner_blockCasimirOp_symm [Fintype V] [LinearOrder V] (gen : SUNGenerators N)
    (B : Finset V) (ψ φ : FockSpace V N) :
    fockInner (blockCasimirOp gen B ψ) φ = fockInner ψ (blockCasimirOp gen B φ) := by
  have hre : ∀ r (u v : FockSpace V N),
      fockInner (blockGenReOp gen r B u) v = fockInner u (blockGenReOp gen r B v) := by
    intro r u v
    rw [blockGenReOp_def]
    simp only [LinearMap.sum_apply]
    simp_rw [sunGenReOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [fockInner_sum_left, fockInner_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fockInner_sum_left, fockInner_sum_right]
    simp_rw [fockInner_sum_left, fockInner_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hherm : (gen.mat r a b).re = (gen.mat r b a).re := by
      have h := congr_arg Complex.re (congr_fun (congr_fun (gen.isHermitian r).eq b) a)
      simpa using h
    rw [fockInner_smul_left, fockInner_smul_right, fockInner_createOp,
      fockInner_symm (annihilateOp i b u), ← fockInner_createOp i b (annihilateOp i a v) u,
      fockInner_symm _ u, hherm]
  have him : ∀ r (u v : FockSpace V N),
      fockInner (blockGenImOp gen r B u) v = - fockInner u (blockGenImOp gen r B v) := by
    intro r u v
    rw [blockGenImOp_def]
    simp only [LinearMap.sum_apply]
    simp_rw [sunGenImOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [fockInner_sum_left, fockInner_sum_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fockInner_sum_left, fockInner_sum_right]
    simp_rw [fockInner_sum_left, fockInner_sum_right]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hskew : (gen.mat r a b).im = -(gen.mat r b a).im := by
      have h := congr_arg Complex.im (congr_fun (congr_fun (gen.isHermitian r).eq b) a)
      exact neg_eq_iff_eq_neg.mp (by simpa using h)
    rw [fockInner_smul_left, fockInner_smul_right, fockInner_createOp,
      fockInner_symm (annihilateOp i b u), ← fockInner_createOp i b (annihilateOp i a v) u,
      fockInner_symm _ u, hskew]
    ring
  rw [blockCasimirOp_def]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (blockGenImOp gen r B (blockGenImOp gen r B ψ)),
    fockInner_add_left, fockInner_smul_left, sub_eq_add_neg,
    ← neg_one_smul ℝ (blockGenImOp gen r B (blockGenImOp gen r B φ)),
    fockInner_add_right, fockInner_smul_right, hre, hre, him, him]
  ring

/-- Expression of `blockCasimirOp gen B` in terms of block flavor operators `blockFlavorOp B`:
for `1 ≤ N`,
`blockCasimirOp gen B = (1 / 2) ∑_{a, b} E_B(a, b) ∘ₗ E_B(b, a) - (1 / (2N)) (∑_a E_B(a, a))^2`. -/
theorem blockCasimirOp_eq_blockFlavorOp [DecidableEq V] (gen : SUNGenerators N)
    (hN : 1 ≤ N) (B : Finset V) (ψ : FockSpace V N) :
    blockCasimirOp gen B ψ =
      (1 / 2 : ℝ) • (∑ a : Fin N, ∑ b : Fin N,
        blockFlavorOp B a b (blockFlavorOp B b a ψ)) -
      (1 / (2 * (N : ℝ))) •
        ((∑ a : Fin N, blockFlavorOp B a a) ((∑ a : Fin N, blockFlavorOp B a a) ψ)) := by
  have _ : (0 : ℕ) < N := hN
  have hcomp : ∀ a b c d : Fin N,
      ∑ r : Fin (N ^ 2 - 1),
        ((gen.mat r a b).re * (gen.mat r c d).re -
         (gen.mat r a b).im * (gen.mat r c d).im) =
      (1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
        (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0)) := by
    intro a b c d
    have hsum_re : (∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d).re =
        ∑ r : Fin (N ^ 2 - 1),
          ((gen.mat r a b).re * (gen.mat r c d).re -
           (gen.mat r a b).im * (gen.mat r c d).im) := by
      simp only [Complex.re_sum, Complex.mul_re]
    have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    have hscale : ∀ z : ℂ, ((1 / (N : ℂ)) * z).re = (1 / (N : ℝ)) * z.re := fun z ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
        Complex.re_ofReal_mul]
    rw [← hsum_re, sunGenerators_completeness gen a b c d, hhalf, Complex.sub_re, hscale]
    have hite1 : ((if a = d ∧ b = c then (1 : ℂ) else 0).re) =
        if a = d ∧ b = c then 1 else 0 := by split_ifs <;> simp
    have hite2 : ((if a = b ∧ c = d then (1 : ℂ) else 0).re) =
        if a = b ∧ c = d then 1 else 0 := by split_ifs <;> simp
    rw [hite1, hite2]
  have hgen_re : ∀ r : Fin (N ^ 2 - 1),
      blockGenReOp gen r B =
        ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).re • blockFlavorOp B a b := fun r ↦ by
    rw [blockGenReOp_def]
    simp_rw [sunGenReOp_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [blockFlavorOp, Finset.smul_sum]
  have hgen_im : ∀ r : Fin (N ^ 2 - 1),
      blockGenImOp gen r B =
        ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).im • blockFlavorOp B a b := fun r ↦ by
    rw [blockGenImOp_def]
    simp_rw [sunGenImOp_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [blockFlavorOp, Finset.smul_sum]
  have hre : ∀ r : Fin (N ^ 2 - 1),
      blockGenReOp gen r B (blockGenReOp gen r B ψ) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          ((gen.mat r a b).re * (gen.mat r c d).re) •
            blockFlavorOp B a b (blockFlavorOp B c d ψ) := fun r ↦ by
    rw [hgen_re r]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, smul_smul]
  have him : ∀ r : Fin (N ^ 2 - 1),
      blockGenImOp gen r B (blockGenImOp gen r B ψ) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          ((gen.mat r a b).im * (gen.mat r c d).im) •
            blockFlavorOp B a b (blockFlavorOp B c d ψ) := fun r ↦ by
    rw [hgen_im r]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, smul_smul]
  have hsub : ∀ r : Fin (N ^ 2 - 1),
      blockGenReOp gen r B (blockGenReOp gen r B ψ) -
        blockGenImOp gen r B (blockGenImOp gen r B ψ) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          ((gen.mat r a b).re * (gen.mat r c d).re -
           (gen.mat r a b).im * (gen.mat r c d).im) •
            blockFlavorOp B a b (blockFlavorOp B c d ψ) := fun r ↦ by
    rw [hre r, him r, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [sub_smul]
  have hdot_expand : blockCasimirOp gen B ψ =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
          (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
          blockFlavorOp B a b (blockFlavorOp B c d ψ) := by
    rw [blockCasimirOp_def]
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun r _ ↦ hsub r]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_smul, hcomp a b c d]
  rw [hdot_expand]
  have hsplit : ∀ a b c d : Fin N,
      ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
        (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
        blockFlavorOp B a b (blockFlavorOp B c d ψ) =
      (1 / 2 : ℝ) • ((if a = d ∧ b = c then (1 : ℝ) else 0) •
        blockFlavorOp B a b (blockFlavorOp B c d ψ)) -
      (1 / (2 * (N : ℝ))) • ((if a = b ∧ c = d then (1 : ℝ) else 0) •
        blockFlavorOp B a b (blockFlavorOp B c d ψ)) := fun a b c d ↦ by
    rw [mul_sub, sub_smul, ← smul_smul, ← mul_assoc, ← smul_smul,
      show (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) by ring]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.smul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hda; simp [Ne.symm hda]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro c _ hcb; refine Finset.sum_eq_zero fun d _ ↦ ?_; simp [Ne.symm hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · congr 1
    simp only [LinearMap.sum_apply, map_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro b _ hba; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Every block flavor operator `E_B(x, y)` commutes with `blockCasimirOp gen B` when `1 ≤ N`. -/
theorem blockCasimirOp_comm_blockFlavorOp [DecidableEq V] (gen : SUNGenerators N)
    (hN : 1 ≤ N) (B : Finset V) (x y : Fin N) (ψ : FockSpace V N) :
    blockCasimirOp gen B (blockFlavorOp B x y ψ) =
      blockFlavorOp B x y (blockCasimirOp gen B ψ) := by
  have hcas := blockCasimirOp_eq_blockFlavorOp gen hN B
  rw [hcas (blockFlavorOp B x y ψ), hcas ψ, map_sub, map_smul, map_smul]
  have hcomm_quad :
      ∑ a : Fin N, ∑ b : Fin N, blockFlavorOp B a b (blockFlavorOp B b a (blockFlavorOp B x y ψ)) =
      blockFlavorOp B x y
        (∑ a : Fin N, ∑ b : Fin N, blockFlavorOp B a b (blockFlavorOp B b a ψ)) := by
    have hcomm_pair : ∀ a b : Fin N,
        blockFlavorOp B a b (blockFlavorOp B b a (blockFlavorOp B x y ψ)) -
        blockFlavorOp B x y (blockFlavorOp B a b (blockFlavorOp B b a ψ)) =
        (if a = x then blockFlavorOp B a b (blockFlavorOp B b y ψ) else 0) -
        (if y = b then blockFlavorOp B a b (blockFlavorOp B x a ψ) else 0) +
        ((if b = x then blockFlavorOp B a y (blockFlavorOp B b a ψ) else 0) -
         (if y = a then blockFlavorOp B x b (blockFlavorOp B b a ψ) else 0)) := by
      intro a b
      have hc1 := blockFlavorOp_comm B b a x y ψ
      have hc2 := blockFlavorOp_comm B a b x y (blockFlavorOp B b a ψ)
      calc blockFlavorOp B a b (blockFlavorOp B b a (blockFlavorOp B x y ψ)) -
            blockFlavorOp B x y (blockFlavorOp B a b (blockFlavorOp B b a ψ))
          = blockFlavorOp B a b (blockFlavorOp B b a (blockFlavorOp B x y ψ) -
              blockFlavorOp B x y (blockFlavorOp B b a ψ)) +
            (blockFlavorOp B a b (blockFlavorOp B x y (blockFlavorOp B b a ψ)) -
              blockFlavorOp B x y (blockFlavorOp B a b (blockFlavorOp B b a ψ))) := by
            rw [map_sub]; abel
        _ = (if a = x then blockFlavorOp B a b (blockFlavorOp B b y ψ) else 0) -
              (if y = b then blockFlavorOp B a b (blockFlavorOp B x a ψ) else 0) +
            ((if b = x then blockFlavorOp B a y (blockFlavorOp B b a ψ) else 0) -
             (if y = a then blockFlavorOp B x b (blockFlavorOp B b a ψ) else 0)) := by
            rw [hc1, hc2, map_sub]
            split_ifs <;> simp
    rw [← sub_eq_zero, map_sum]
    simp_rw [map_sum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hcomm_pair]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ a : Fin N, ∑ b : Fin N,
        if a = x then blockFlavorOp B a b (blockFlavorOp B b y ψ) else 0) =
        ∑ b : Fin N, blockFlavorOp B x b (blockFlavorOp B b y ψ) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hax]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hs2 : (∑ a : Fin N, ∑ b : Fin N,
        if y = b then blockFlavorOp B a b (blockFlavorOp B x a ψ) else 0) =
        ∑ a : Fin N, blockFlavorOp B a y (blockFlavorOp B x a ψ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hs3 : (∑ a : Fin N, ∑ b : Fin N,
        if b = x then blockFlavorOp B a y (blockFlavorOp B b a ψ) else 0) =
        ∑ a : Fin N, blockFlavorOp B a y (blockFlavorOp B x a ψ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hs4 : (∑ a : Fin N, ∑ b : Fin N,
        if y = a then blockFlavorOp B x b (blockFlavorOp B b a ψ) else 0) =
        ∑ b : Fin N, blockFlavorOp B x b (blockFlavorOp B b y ψ) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro a _ hay; refine Finset.sum_eq_zero fun b _ ↦ ?_; simp [hay.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hs1, hs2, hs3, hs4]; abel
  have hcomm_tot :
      (∑ a : Fin N, blockFlavorOp B a a)
        ((∑ a : Fin N, blockFlavorOp B a a) (blockFlavorOp B x y ψ)) =
      blockFlavorOp B x y
        ((∑ a : Fin N, blockFlavorOp B a a) ((∑ a : Fin N, blockFlavorOp B a a) ψ)) := by
    have h1 : ∀ u : FockSpace V N,
        (∑ a : Fin N, blockFlavorOp B a a) (blockFlavorOp B x y u) =
        blockFlavorOp B x y ((∑ a : Fin N, blockFlavorOp B a a) u) := fun u ↦ by
      rw [← sub_eq_zero]
      simp only [LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ a : Fin N,
          blockFlavorOp B a a (blockFlavorOp B x y u) -
            blockFlavorOp B x y (blockFlavorOp B a a u) =
          (if a = x then blockFlavorOp B x y u else 0) -
          (if y = a then blockFlavorOp B x y u else 0) := fun a ↦ by
        rw [blockFlavorOp_comm]
        split_ifs with h1 h2 <;> simp_all
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
    rw [h1 ψ, h1 ((∑ a : Fin N, blockFlavorOp B a a) ψ)]
  rw [hcomm_quad, hcomm_tot]

/-- Number of sites in `B` carrying flavor `a` in configuration `S`. -/
@[expose] noncomputable def blockWeight {V : Type*} {N : ℕ} [DecidableEq V] (B : Finset V)
    (S : Finset (V ×ₗ Fin N)) (a : Fin N) : ℕ :=
  (B.filter (fun i ↦ siteFlavorOpt S i = some a)).card

private lemma ofLex_modeIdx_fst_b (i : V) (a : Fin N) : (ofLex (modeIdx i a)).1 = i := rfl

private lemma ofLex_modeIdx_snd_b (i : V) (a : Fin N) : (ofLex (modeIdx i a)).2 = a := rfl

private lemma modeIdx_inj_b (i j : V) (a b : Fin N) :
    modeIdx i a = modeIdx j b → i = j ∧ a = b := fun h ↦
  ⟨(ofLex_modeIdx_fst_b i a).symm.trans ((congr_arg (fun p ↦ (ofLex p).1) h).trans
    (ofLex_modeIdx_fst_b j b)),
   (ofLex_modeIdx_snd_b i a).symm.trans ((congr_arg (fun p ↦ (ofLex p).2) h).trans
    (ofLex_modeIdx_snd_b j b))⟩

/-- Action of `createOp i a ∘ₗ annihilateOp i b` on a single-occupancy basis vector. -/
theorem createOp_annihilateOp_sameSite_fockBasis [Fintype V] [LinearOrder V] (i : V)
    (a b : Fin N) {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) :
    createOp i a (annihilateOp i b (fockBasis S)) =
      if siteFlavorOpt S i = some b then
        fockBasis (insert (modeIdx i a) (S.erase (modeIdx i b)))
      else 0 := by
  by_cases hSi : siteFlavorOpt S i = some b
  · rw [ite_eq_left hSi]
    have hm := mem_of_siteFlavorOpt_eq_some hSi
    have hfi := (siteFlavorOpt_eq_some_iff S i b).mp hSi
    rw [annihilateOp_fockBasis, ite_eq_left hm, map_smul, createOp_fockBasis]
    have hnot : modeIdx i a ∉ S.erase (modeIdx i b) := by
      intro hmem
      have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hmem, rfl⟩
      rw [hfi, Finset.mem_singleton] at hf
      exact (Finset.ne_of_mem_erase hmem) hf
    rw [ite_eq_right hnot, smul_smul, ← pow_add]
    have hfilt : (S.erase (modeIdx i b)).filter (· < modeIdx i a) =
        S.filter (· < modeIdx i b) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨hne, hpS⟩, hlt⟩ ↦ ⟨hpS, ?_⟩, fun ⟨hpS, hlt⟩ ↦ ⟨⟨?_, hpS⟩, ?_⟩⟩
      · have hs : (ofLex p).1 ≠ i := fun heq ↦ by
          have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = i) := Finset.mem_filter.mpr ⟨hpS, heq⟩
          rw [hfi, Finset.mem_singleton] at hf; exact hne hf
        exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_ne
          ((Prod.Lex.lt_iff.mp hlt).elim le_of_lt (fun h ↦ le_of_eq h.1)) hs))
      · rintro rfl; exact lt_irrefl _ hlt
      · have hs : (ofLex p).1 ≠ i := fun heq ↦ by
          have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = i) := Finset.mem_filter.mpr ⟨hpS, heq⟩
          rw [hfi, Finset.mem_singleton] at hf; exact lt_irrefl _ (hf ▸ hlt)
        exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_ne
          ((Prod.Lex.lt_iff.mp hlt).elim le_of_lt (fun h ↦ le_of_eq h.1)) hs))
    rw [hfilt, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]
  · rw [ite_eq_right hSi, annihilateOp_fockBasis, ite_eq_right, map_zero]
    intro hm; exact hSi (siteFlavorOpt_of_isSingleOccupancy hS hm)

private lemma isSingleOccupancy_replaceSite [DecidableEq V] {i : V} (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) (hi : siteFlavorOpt S i = some b) :
    IsSingleOccupancy (insert (modeIdx i a) (S.erase (modeIdx i b))) := by
  intro k
  have hfi := (siteFlavorOpt_eq_some_iff S i b).mp hi
  by_cases hki : k = i
  · subst hki
    have hf : (insert (modeIdx k a) (S.erase (modeIdx k b))).filter
        (fun p ↦ (ofLex p).1 = k) = {modeIdx k a} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst_b]⟩⟩
      rintro ⟨rfl | ⟨hne, hpS⟩, hpk⟩
      · rfl
      · have hf' : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) := Finset.mem_filter.mpr ⟨hpS, hpk⟩
        rw [hfi, Finset.mem_singleton] at hf'; exact absurd hf' hne
    rw [hf]; exact le_of_eq (Finset.card_singleton _)
  · have hf : (insert (modeIdx i a) (S.erase (modeIdx i b))).filter
        (fun p ↦ (ofLex p).1 = k) = S.filter (fun p ↦ (ofLex p).1 = k) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun ⟨hpS, hpk⟩ ↦ ⟨Or.inr ⟨?_, hpS⟩, hpk⟩⟩
      · rintro ⟨rfl | ⟨_, hpS⟩, hpk⟩
        · exact absurd (by simpa [ofLex_modeIdx_fst_b] using hpk) (Ne.symm hki)
        · exact ⟨hpS, hpk⟩
      · rintro rfl; exact hki (by simpa [ofLex_modeIdx_fst_b] using hpk.symm)
    rw [hf]; exact hS k

private lemma siteFlavorOpt_replaceSite [DecidableEq V] {i : V} (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) (hi : siteFlavorOpt S i = some b) (k : V) :
    siteFlavorOpt (insert (modeIdx i a) (S.erase (modeIdx i b))) k =
      if k = i then some a else siteFlavorOpt S k := by
  have hS' := isSingleOccupancy_replaceSite a b hS hi
  have hfi := (siteFlavorOpt_eq_some_iff S i b).mp hi
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]
    exact siteFlavorOpt_of_isSingleOccupancy hS' (Finset.mem_insert_self _ _)
  · rw [ite_eq_right hki]
    cases hSk : siteFlavorOpt S k with
    | none =>
      have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSk
      by_contra hne
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
      have hm := mem_of_siteFlavorOpt_eq_some hc
      simp only [Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with heq | ⟨_, hmS⟩
      · exact hki (modeIdx_inj_b _ _ _ _ heq).1
      · exact hno c hmS
    | some c =>
      refine siteFlavorOpt_of_isSingleOccupancy hS' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun heq ↦ hki (modeIdx_inj_b _ _ _ _ heq).1, mem_of_siteFlavorOpt_eq_some hSk⟩))

private lemma blockFlavorOp_diag_fockBasis [Fintype V] [LinearOrder V] (B : Finset V)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) (a : Fin N) :
    blockFlavorOp B a a (fockBasis S) = (blockWeight B S a : ℝ) • fockBasis S := by
  dsimp only [blockFlavorOp]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  have hterm : ∀ i : V, createOp i a (annihilateOp i a (fockBasis S)) =
      if siteFlavorOpt S i = some a then fockBasis S else 0 := fun i ↦ by
    rw [createOp_annihilateOp_sameSite_fockBasis i a a hS]
    split_ifs with hSi
    · rw [Finset.insert_erase (mem_of_siteFlavorOpt_eq_some hSi)]
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, blockWeight]

/-- Subspace of single-occupancy Fock states with all `N + 1` sites of `B` occupied. -/
@[expose] noncomputable def fullBlockSubspace (V : Type*) [Fintype V] [LinearOrder V] (N : ℕ)
    (B : Finset V) : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
    IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N + 1 ∧
    v = fockBasis S}

/-- `blockFlavorOp B a b` preserves `fullBlockSubspace V N B`. -/
theorem blockFlavorOp_mem_fullBlockSubspace [Fintype V] [LinearOrder V] (B : Finset V)
    (a b : Fin N) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) :
    blockFlavorOp B a b ψ ∈ fullBlockSubspace V N B := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨S, hS, hcard, rfl⟩
  dsimp only [blockFlavorOp]
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  dsimp only [LinearMap.comp_apply]
  rw [createOp_annihilateOp_sameSite_fockBasis i a b hS]
  split_ifs with hSi
  · refine Submodule.subset_span ⟨insert (modeIdx i a) (S.erase (modeIdx i b)),
      isSingleOccupancy_replaceSite a b hS hSi, ?_, rfl⟩
    rw [← hcard]
    congr 1; ext k
    simp only [Finset.mem_filter, siteFlavorOpt_replaceSite a b hS hSi]
    refine ⟨fun ⟨hkB, hne⟩ ↦ ⟨hkB, ?_⟩, fun ⟨hkB, hne⟩ ↦ ⟨hkB, ?_⟩⟩
    · split_ifs at hne with hki
      · subst hki; simp [hSi]
      · exact hne
    · split_ifs with hki
      · simp
      · exact hne
  · exact Submodule.zero_mem _

/-- `blockCasimirOp gen B` preserves `fullBlockSubspace V N B`. -/
theorem blockCasimirOp_mem_fullBlockSubspace [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (hN : 1 ≤ N) (B : Finset V) {ψ : FockSpace V N}
    (hψ : ψ ∈ fullBlockSubspace V N B) :
    blockCasimirOp gen B ψ ∈ fullBlockSubspace V N B := by
  rw [blockCasimirOp_eq_blockFlavorOp gen hN B ψ]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      blockFlavorOp_mem_fullBlockSubspace B a b (blockFlavorOp_mem_fullBlockSubspace B b a hψ)
  · have hsum : ∀ u ∈ fullBlockSubspace V N B,
        (∑ a : Fin N, blockFlavorOp B a a) u ∈ fullBlockSubspace V N B := fun u hu ↦ by
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun a _ ↦ blockFlavorOp_mem_fullBlockSubspace B a a hu
    exact hsum _ (hsum ψ hψ)

/-- Orthogonal projector onto states with fixed block flavor weight `w` on `B`. -/
@[expose] noncomputable def weightProj {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (B : Finset V) (w : Fin N → ℕ) : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦
    if ∀ a : Fin N, blockWeight B S a = w a then fockBasis S else 0

/-- Action of `weightProj B w` on `fockBasis S`. -/
@[simp] theorem weightProj_fockBasis {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (B : Finset V) (w : Fin N → ℕ) (S : Finset (V ×ₗ Fin N)) :
    weightProj B w (fockBasis S) =
      if ∀ a : Fin N, blockWeight B S a = w a then fockBasis S else 0 := by
  dsimp only [weightProj]; exact Module.Basis.constr_basis fockBasis ℝ _ S

/-- `weightProj B w` preserves `fullBlockSubspace V N B`. -/
theorem weightProj_mem_fullBlockSubspace [Fintype V] [LinearOrder V] (B : Finset V)
    (w : Fin N → ℕ) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) :
    weightProj B w ψ ∈ fullBlockSubspace V N B := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨S, hS, hcard, rfl⟩
  rw [weightProj_fockBasis]
  split_ifs
  · exact Submodule.subset_span ⟨S, hS, hcard, rfl⟩
  · exact Submodule.zero_mem _

/-- Diagonal action of `blockFlavorOp B a a` on the weight-`w` subspace. -/
theorem blockFlavorOp_diag_weightProj [Fintype V] [LinearOrder V] (B : Finset V)
    (w : Fin N → ℕ) (a : Fin N) {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) :
    blockFlavorOp B a a (weightProj B w ψ) = (w a : ℝ) • weightProj B w ψ := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add, map_add, smul_add, ha, hb])
    (fun r _ _ ha ↦ by rw [map_smul, map_smul, ha, smul_comm]) hψ
  rintro _ ⟨S, hS, _, rfl⟩
  rw [weightProj_fockBasis]
  split_ifs with hw
  · rw [blockFlavorOp_diag_fockBasis B hS a, hw a]
  · simp

private lemma blockWeight_replaceSite [DecidableEq V] {B : Finset V} {i : V} (hiB : i ∈ B)
    (a b : Fin N) {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S)
    (hSi : siteFlavorOpt S i = some b) (c : Fin N) :
    blockWeight B (insert (modeIdx i a) (S.erase (modeIdx i b))) c =
      if a = b then blockWeight B S c
      else if c = a then blockWeight B S a + 1
      else if c = b then blockWeight B S b - 1
      else blockWeight B S c := by
  dsimp only [blockWeight]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Finset.insert_erase (mem_of_siteFlavorOpt_eq_some hSi)]
  · rw [ite_eq_right hab]
    set S' := insert (modeIdx i a) (S.erase (modeIdx i b))
    have hfi : ∀ k, siteFlavorOpt S' k = if k = i then some a else siteFlavorOpt S k :=
      siteFlavorOpt_replaceSite a b hS hSi
    by_cases hca : c = a
    · subst hca; rw [ite_eq_left rfl]
      have hfilt : B.filter (fun k ↦ siteFlavorOpt S' k = some c) =
          insert i (B.filter (fun k ↦ siteFlavorOpt S k = some c)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, hfi]
        refine ⟨?_, ?_⟩
        · rintro ⟨hkB, hk⟩
          by_cases hki : k = i
          · exact Or.inl hki
          · rw [ite_eq_right hki] at hk; exact Or.inr ⟨hkB, hk⟩
        · rintro (rfl | ⟨hkB, hk⟩)
          · simp [hiB]
          · refine ⟨hkB, ?_⟩; split_ifs with hki
            · rfl
            · exact hk
      have hnot : i ∉ B.filter (fun k ↦ siteFlavorOpt S k = some c) := fun hmem ↦ by
        have := (Finset.mem_filter.mp hmem).2
        rw [hSi, Option.some.injEq] at this; exact hab this.symm
      rw [hfilt, Finset.card_insert_of_notMem hnot]
    · rw [ite_eq_right hca]
      by_cases hcb : c = b
      · subst hcb; rw [ite_eq_left rfl]
        have hfilt : B.filter (fun k ↦ siteFlavorOpt S' k = some c) =
            (B.filter (fun k ↦ siteFlavorOpt S k = some c)).erase i := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, hfi]
          refine ⟨?_, fun ⟨hki, hkB, hk⟩ ↦ ⟨hkB, by rw [ite_eq_right hki]; exact hk⟩⟩
          rintro ⟨hkB, hk⟩
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte, Option.some.injEq] at hk
            exact absurd hk.symm hca
          · rw [ite_eq_right hki] at hk; exact ⟨hki, hkB, hk⟩
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiB, hSi⟩)]
      · rw [ite_eq_right hcb]
        congr 1; ext k; simp only [Finset.mem_filter, hfi]
        by_cases hki : k = i
        · subst hki; simp [hSi, Ne.symm hca, Ne.symm hcb]
        · simp [hki]

/-- Sum of block weights equals number of occupied sites in `B`. -/
theorem blockWeight_sum [DecidableEq V] (B : Finset V) {S : Finset (V ×ₗ Fin N)} :
    ∑ a : Fin N, blockWeight B S a =
      (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card := by
  dsimp only [blockWeight]
  rw [← Finset.card_biUnion]
  · congr 1; ext i; simp [Option.ne_none_iff_exists']
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun i ha hb ↦ ?_
    simp only [Finset.mem_filter] at ha hb
    exact hab (Option.some.inj (ha.2.symm.trans hb.2))

private lemma blockCasimirOp_mem_weight [Fintype V] [LinearOrder V] (gen : SUNGenerators N)
    (hN : 1 ≤ N) (B : Finset V) (w : Fin N → ℕ) {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleOccupancy S) (hw : ∀ a : Fin N, blockWeight B S a = w a) :
    blockCasimirOp gen B (fockBasis S) ∈
      Submodule.span ℝ {v : FockSpace V N | ∃ T : Finset (V ×ₗ Fin N),
        IsSingleOccupancy T ∧ (∀ a : Fin N, blockWeight B T a = w a) ∧ v = fockBasis T} := by
  have h1 : ∀ a b : Fin N,
      blockFlavorOp B a b (blockFlavorOp B b a (fockBasis S)) ∈
      Submodule.span ℝ {v : FockSpace V N | ∃ T : Finset (V ×ₗ Fin N),
        IsSingleOccupancy T ∧ (∀ c : Fin N, blockWeight B T c = w c) ∧ v = fockBasis T} := by
    intro a b
    dsimp only [blockFlavorOp]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hcomm : (createOp i a) (annihilateOp i b
          (∑ x ∈ B, (createOp x b) ((annihilateOp x a) (fockBasis S)))) =
        ∑ x ∈ B, (createOp i a) (annihilateOp i b
          ((createOp x b) ((annihilateOp x a) (fockBasis S)))) := by
      rw [map_sum, map_sum]
    rw [hcomm]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [createOp_annihilateOp_sameSite_fockBasis j b a hS]
    split_ifs with hSj
    · set S1 := insert (modeIdx j b) (S.erase (modeIdx j a))
      have hS1 : IsSingleOccupancy S1 := isSingleOccupancy_replaceSite b a hS hSj
      rw [createOp_annihilateOp_sameSite_fockBasis i a b hS1]
      split_ifs with hS1i
      · set S2 := insert (modeIdx i a) (S1.erase (modeIdx i b))
        refine Submodule.subset_span ⟨S2, isSingleOccupancy_replaceSite a b hS1 hS1i,
          fun c ↦ ?_, rfl⟩
        rw [← hw c, blockWeight_replaceSite hi a b hS1 hS1i c,
          blockWeight_replaceSite hj b a hS hSj c]
        by_cases hab : a = b
        · simp [hab]
        · have hne : b ≠ a := Ne.symm hab
          have hpos_a : 0 < blockWeight B S a := Finset.card_pos.mpr
            ⟨j, Finset.mem_filter.mpr ⟨hj, hSj⟩⟩
          have hS1_b : 0 < blockWeight B S1 b := Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨hi, hS1i⟩⟩
          have hS1_a : blockWeight B S1 a = blockWeight B S a - 1 := by
            dsimp [S1]; rw [blockWeight_replaceSite hj b a hS hSj a, ite_eq_right hne,
              ite_eq_right hab, ite_eq_left rfl]
          have hS1_b_eq : blockWeight B S1 b = blockWeight B S b + 1 := by
            dsimp [S1]; rw [blockWeight_replaceSite hj b a hS hSj b, ite_eq_right hne,
              ite_eq_left rfl]
          by_cases hca : c = a
          · subst hca; rw [ite_eq_right hab, ite_eq_left rfl, hS1_a]; omega
          · by_cases hcb : c = b
            · subst hcb; rw [ite_eq_right hab, ite_eq_right hca, ite_eq_left rfl, hS1_b_eq]; omega
            · simp [hab, hne, hca, hcb]
      · exact Submodule.zero_mem _
    · rw [map_zero, map_zero]; exact Submodule.zero_mem _
  have h2 : (∑ a : Fin N, blockFlavorOp B a a) ((∑ a : Fin N, blockFlavorOp B a a) (fockBasis S)) ∈
      Submodule.span ℝ {v : FockSpace V N | ∃ T : Finset (V ×ₗ Fin N),
        IsSingleOccupancy T ∧ (∀ c : Fin N, blockWeight B T c = w c) ∧ v = fockBasis T} := by
    simp only [LinearMap.sum_apply, blockFlavorOp_diag_fockBasis B hS, map_smul,
      ← Finset.sum_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, hw, rfl⟩))
  rw [blockCasimirOp_eq_blockFlavorOp gen hN B]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
    Submodule.sum_mem _ fun b _ ↦ h1 a b)) (Submodule.smul_mem _ _ h2)

/-- `weightProj B w` is self-adjoint under `fockInner`. -/
theorem fockInner_weightProj [Fintype V] [LinearOrder V] (B : Finset V) (w : Fin N → ℕ)
    (ψ φ : FockSpace V N) :
    fockInner (weightProj B w ψ) φ = fockInner ψ (weightProj B w φ) := by
  refine fockInner_linearMap_eq_of_basis _ _ (fun S T ↦ ?_) ψ φ
  rw [weightProj_fockBasis, weightProj_fockBasis]
  by_cases hS : ∀ a : Fin N, blockWeight B S a = w a <;>
    by_cases hT : ∀ a : Fin N, blockWeight B T a = w a
  · rw [ite_eq_left hS, ite_eq_left hT]
  · rw [ite_eq_left hS, ite_eq_right hT, fockInner_zero_right, fockInner_fockBasis, ite_eq_right]
    intro hST; exact hT (hST ▸ hS)
  · rw [ite_eq_right hS, ite_eq_left hT, fockInner_zero_left, fockInner_fockBasis, ite_eq_right]
    intro hST; exact hS (hST.symm ▸ hT)
  · rw [ite_eq_right hS, ite_eq_right hT, fockInner_zero_left, fockInner_zero_right]

/-- `weightProj B w` commutes with `blockCasimirOp gen B` on `fullBlockSubspace V N B`. -/
theorem weightProj_comm_blockCasimirOp [Fintype V] [LinearOrder V] (gen : SUNGenerators N)
    (hN : 1 ≤ N) (B : Finset V) (w : Fin N → ℕ) {ψ : FockSpace V N}
    (hψ : ψ ∈ fullBlockSubspace V N B) :
    weightProj B w (blockCasimirOp gen B ψ) = blockCasimirOp gen B (weightProj B w ψ) := by
  have hbasis : ∀ S : Finset (V ×ₗ Fin N), IsSingleOccupancy S →
      weightProj B w (blockCasimirOp gen B (fockBasis S)) =
        blockCasimirOp gen B (weightProj B w (fockBasis S)) := by
    intro S hS
    rw [weightProj_fockBasis]
    split_ifs with hSw
    · have hmem := blockCasimirOp_mem_weight gen hN B w hS hSw
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
          rw [map_add, ha, hb]) (fun r _ _ ha ↦ by rw [map_smul, ha]) hmem
      rintro _ ⟨T, _, hTw, rfl⟩
      rw [weightProj_fockBasis, ite_eq_left hTw]
    · rw [map_zero]
      have hmem := blockCasimirOp_mem_weight gen hN B (blockWeight B S) hS (fun _ ↦ rfl)
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
          rw [map_add, ha, hb, add_zero]) (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem
      rintro _ ⟨T, _, hTw, rfl⟩
      rw [weightProj_fockBasis, ite_eq_right]
      intro hTw'
      exact hSw (fun a ↦ (hTw a).symm.trans (hTw' a))
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add, map_add, map_add, map_add, ha, hb])
    (fun r _ _ ha ↦ by rw [map_smul, map_smul, map_smul, map_smul, ha]) hψ
  rintro _ ⟨S, hS, _, rfl⟩
  exact hbasis S hS

/-- Raising/lowering `blockFlavorOp B a b` shifts block weight `w` by `e_a - e_b`. -/
theorem blockFlavorOp_weightProj_mem [Fintype V] [LinearOrder V] (B : Finset V)
    (a b : Fin N) (hab : a ≠ b) (w : Fin N → ℕ) {ψ : FockSpace V N}
    (hψ : ψ ∈ fullBlockSubspace V N B) :
    blockFlavorOp B a b (weightProj B w ψ) ∈
      Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
        IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N + 1 ∧
        (∀ c : Fin N, blockWeight B S c =
          if c = a then w a + 1 else if c = b then w b - 1 else w c) ∧
        v = fockBasis S} := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add, map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨S, hS, hcard, rfl⟩
  rw [weightProj_fockBasis]
  split_ifs with hSw
  · dsimp only [blockFlavorOp]
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    dsimp only [LinearMap.comp_apply]
    rw [createOp_annihilateOp_sameSite_fockBasis i a b hS]
    split_ifs with hSi
    · refine Submodule.subset_span ⟨insert (modeIdx i a) (S.erase (modeIdx i b)),
        isSingleOccupancy_replaceSite a b hS hSi, ?_, fun c ↦ ?_, rfl⟩
      · rw [← hcard]; congr 1; ext k
        simp only [Finset.mem_filter, siteFlavorOpt_replaceSite a b hS hSi]
        refine ⟨fun ⟨hkB, hne⟩ ↦ ⟨hkB, ?_⟩, fun ⟨hkB, hne⟩ ↦ ⟨hkB, ?_⟩⟩
        · split_ifs at hne with hki
          · subst hki; simp [hSi]
          · exact hne
        · split_ifs with hki
          · simp
          · exact hne
      · rw [blockWeight_replaceSite hi a b hS hSi c, ite_eq_right hab]
        split_ifs <;> simp [hSw]
    · exact Submodule.zero_mem _
  · simp

/-- Every nonzero state in `fullBlockSubspace V N B` has a nonzero block-weight component. -/
theorem exists_nonzero_weightProj [Fintype V] [LinearOrder V] (B : Finset V)
    {ψ : FockSpace V N} (hψ : ψ ∈ fullBlockSubspace V N B) (hne : ψ ≠ 0) :
    ∃ (w : Fin N → ℕ), (∑ a : Fin N, w a = N + 1) ∧ weightProj B w ψ ≠ 0 := by
  have hcoeff_inner : ∀ (S : Finset (V ×ₗ Fin N)) (y : FockSpace V N),
      fockInner (fockBasis S) y = fockBasis.repr y S := by
    intro S y
    conv_lhs => rw [← fockBasis.sum_repr y]
    rw [fockInner_sum_right, Finset.sum_eq_single S]
    · rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_left rfl, mul_one]
    · intro T _ hTS
      rw [fockInner_smul_right, fockInner_fockBasis, ite_eq_right hTS.symm, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ S) hs
  have hnot : ∃ S : Finset (V ×ₗ Fin N), IsSingleOccupancy S ∧
      (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N + 1 ∧
      fockBasis.repr ψ S ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : fockInner ψ ψ = 0 := by
      refine Submodule.span_induction (p := fun u _ ↦ fockInner u ψ = 0) ?_
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [fockInner_add_left, ha, hb, zero_add])
        (fun r _ _ ha ↦ by rw [fockInner_smul_left, ha, mul_zero]) hψ
      rintro _ ⟨S, hS, hcard, rfl⟩
      rw [hcoeff_inner S ψ]
      exact hnone S hS hcard
    exact hne ((fockInner_self_eq_zero ψ).mp hzero)
  obtain ⟨S, hS, hcard, hcoeff⟩ := hnot
  refine ⟨blockWeight B S, blockWeight_sum B ▸ hcard, fun hz ↦ ?_⟩
  have h1 := congr_arg (fun u ↦ fockInner (fockBasis S) u) hz
  rw [fockInner_zero_right, ← fockInner_weightProj, weightProj_fockBasis,
    ite_eq_left (fun _ ↦ rfl), hcoeff_inner S ψ] at h1
  exact hcoeff h1


end AppendixCBounds

end Papers.arxiv_2307_09500
