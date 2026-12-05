module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.SuperTensor
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Supertraces on the Weyl Superalgebra $W_n$ (Lebedev's Construction)

Formalization of Section 5.2 (`\label{Le}`, Alexey Lebedev's proof of existence of an even
supertrace on the Weyl superalgebra $W_n$) of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- **Canonical supergrading on $W_\sigma(R)$**:
  - `Papers.arxiv_2302_11857.pbwParity`,
    `Papers.arxiv_2302_11857.weylSuperGrading`,
    `Papers.arxiv_2302_11857.instDecompositionWeylSuperGrading`,
    `Papers.arxiv_2302_11857.instGradedAlgebraWeylSuperGrading`:
    the `ZMod 2`-grading on `WeylAlgebra R σ` with `p(X_i) = p(D_i) = 1`.
- **Weight grading and Lebedev's `1 / (x + 1)` supertrace on $W_1$ (`\label{Le}`, L343–388)**:
  - `Papers.arxiv_2302_11857.weylWeightGrading1`,
    `Papers.arxiv_2302_11857.instDecompositionWeylWeightGrading1`,
    `Papers.arxiv_2302_11857.instGradedAlgebraWeylWeightGrading1`,
    `Papers.arxiv_2302_11857.shiftedLaurentAction`,
    `Papers.arxiv_2302_11857.evalAtXEqOneAlgHom`,
    `Papers.arxiv_2302_11857.lebedevEvalAtOne`,
    `Papers.arxiv_2302_11857.lebedevSupertrace1`,
    `Papers.arxiv_2302_11857.lebedevSupertrace1_X_pow_mul_D_pow`,
    `Papers.arxiv_2302_11857.lebedevSupertrace1_case1`,
    `Papers.arxiv_2302_11857.lebedevSupertrace1_case2`,
    `Papers.arxiv_2302_11857.lebedevSupertrace1_isEvenSupertrace`,
    `Papers.arxiv_2302_11857.toPolynomialEndAlgHom_X_pow_of_mem_weight_zero`.
- **Tensor factorization and Lebedev's even supertrace on $W_n$ (`\label{Le}`, L378)**:
  - `Papers.arxiv_2302_11857.weylCongrAlgEquiv`,
    `Papers.arxiv_2302_11857.weylSumAlgEquiv`,
    `Papers.arxiv_2302_11857.lebedevSupertraceFin`,
    `Papers.arxiv_2302_11857.lebedevSupertraceFin_isEvenSupertrace`,
    `Papers.arxiv_2302_11857.lebedevSupertraceFin_one`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 5.2 (`\label{Le}`, lines 335–388).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped TensorProduct DirectSum
open Superalgebra LieSuperalgebra WeylAlgebra

/-! ### PBW basis-partition helper and canonical $\mathbb{Z}/2$-grading on `WeylAlgebra R σ` -/

section BasisPartition

/-- Any partition `deg : ι → G` of a `Module.Basis ι R M` induces an internal direct-sum
decomposition `M = ⨁ g, span {b p | deg p = g}`. -/
@[instance_reducible]
noncomputable def decompositionOfBasisPartition {R M ι G : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [DecidableEq G] (b : Module.Basis ι R M) (deg : ι → G)
    (S : G → Submodule R M)
    (hS : ∀ g : G, S g = Submodule.span R {w : M | ∃ p : ι, deg p = g ∧ b p = w}) :
    DirectSum.Decomposition S :=
  let decomp : M →ₗ[R] ⨁ g : G, ↥(S g) :=
    b.constr R fun p ↦ DirectSum.lof R G (fun g ↦ ↥(S g)) (deg p)
      ⟨b p, by rw [hS]; exact Submodule.subset_span ⟨p, rfl, rfl⟩⟩
  DirectSum.Decomposition.ofLinearMap S decomp
    (b.ext fun p ↦ by
      simp only [decomp, LinearMap.comp_apply, Module.Basis.constr_basis,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply])
    (DirectSum.linearMap_ext R fun g ↦ LinearMap.ext fun ⟨w, hw⟩ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      refine DFinsupp.ext fun g' ↦ Subtype.ext ?_
      let q : M →ₗ[R] M := (S g').subtype.comp ((DFinsupp.lapply g').comp decomp)
      by_cases hgg' : g = g'
      · subst hgg'
        have hle : S g ≤ LinearMap.ker (q - LinearMap.id) := by
          rw [hS g, Submodule.span_le]
          rintro _ ⟨p, rfl, rfl⟩
          change q (b p) - b p = 0
          simp [q, decomp]
        have hqw : q w = w := sub_eq_zero.mp (hle hw)
        simpa [q] using hqw
      · have hle : S g ≤ LinearMap.ker q := by
          rw [hS g, Submodule.span_le]
          rintro _ ⟨p, hp, rfl⟩
          change q (b p) = 0
          simp only [q, LinearMap.comp_apply, Submodule.coe_subtype, DFinsupp.lapply_apply,
            decomp, Module.Basis.constr_basis, DirectSum.lof_eq_of]
          rw [DirectSum.of_eq_of_ne (deg p) g' _ (by rw [hp]; exact Ne.symm hgg')]
          rfl
        have hqw : q w = 0 := hle hw
        have hrhs : ((DirectSum.lof R G (fun k ↦ ↥(S k)) g ⟨w, hw⟩) g' : M) = 0 := by
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne g g' _ (Ne.symm hgg')]
          rfl
        exact (show ((decomp w) g' : M) = q w from rfl).trans (hqw.trans hrhs.symm))

end BasisPartition

section WeylMonomialIdentities

variable {R σ : Type*} [CommRing R]

private lemma finsupp_sum_add_nat (α β : σ →₀ ℕ) :
    ((α + β).sum fun _ n ↦ n) = (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma finsupp_sum_single_nat (i : σ) (d : ℕ) :
    ((Finsupp.single i d).sum fun _ n ↦ n) = d :=
  Finsupp.sum_single_index rfl

private lemma finsupp_sum_eq_add_erase (i : σ) (α : σ →₀ ℕ) :
    (α.sum fun _ n ↦ n) = α i + ((α.erase i).sum fun _ n ↦ n) := by
  classical
  conv_lhs => rw [← Finsupp.single_add_erase i α]
  rw [finsupp_sum_add_nat, finsupp_sum_single_nat]

private lemma single_add_apply_same (i : σ) (d : ℕ) (γ : σ →₀ ℕ) :
    (Finsupp.single i d + γ) i = d + γ i := by
  classical simp

private lemma erase_single_add_eq (i : σ) (d : ℕ) (γ : σ →₀ ℕ) :
    (Finsupp.single i d + γ).erase i = γ.erase i := by
  classical
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Finsupp.erase_ne hji]

private lemma commute_X_XMonomial (i : σ) (γ : σ →₀ ℕ) :
    Commute (WeylAlgebra.X R i) (WeylAlgebra.XMonomial R γ) := by
  classical
  induction γ using Finsupp.induction with
  | zero => rw [XMonomial_zero]; exact Commute.one_right _
  | single_add j d γ _ _ ih =>
    rw [XMonomial_add, XMonomial_single]
    exact ((WeylAlgebra.commute_X i j).pow_right d).mul_right ih

private lemma commute_D_DMonomial (i : σ) (γ : σ →₀ ℕ) :
    Commute (WeylAlgebra.D R i) (WeylAlgebra.DMonomial R γ) := by
  classical
  induction γ using Finsupp.induction with
  | zero => rw [DMonomial_zero]; exact Commute.one_right _
  | single_add j d γ _ _ ih =>
    rw [DMonomial_add, DMonomial_single]
    exact ((WeylAlgebra.commute_D i j).pow_right d).mul_right ih

private lemma commute_D_XMonomial_of_apply_eq_zero {i : σ} {γ : σ →₀ ℕ} (hγ : γ i = 0) :
    Commute (WeylAlgebra.D R i) (WeylAlgebra.XMonomial R γ) := by
  classical
  induction γ using Finsupp.induction with
  | zero => rw [XMonomial_zero]; exact Commute.one_right _
  | single_add j d γ _ hd ih =>
    have hji : i ≠ j := by rintro rfl; simp [hd] at hγ
    have hγi : γ i = 0 := (Nat.add_eq_zero_iff.mp (by simpa using hγ)).2
    rw [XMonomial_add, XMonomial_single]
    exact ((WeylAlgebra.commute_D_X_of_ne hji).pow_right d).mul_right (ih hγi)

private lemma commute_X_DMonomial_of_apply_eq_zero {i : σ} {γ : σ →₀ ℕ} (hγ : γ i = 0) :
    Commute (WeylAlgebra.X R i) (WeylAlgebra.DMonomial R γ) := by
  classical
  induction γ using Finsupp.induction with
  | zero => rw [DMonomial_zero]; exact Commute.one_right _
  | single_add j d γ _ hd ih =>
    have hij : j ≠ i := by rintro rfl; simp [hd] at hγ
    have hγi : γ i = 0 := (Nat.add_eq_zero_iff.mp (by simpa using hγ)).2
    rw [DMonomial_add, DMonomial_single]
    exact (((WeylAlgebra.commute_D_X_of_ne hij).symm).pow_right d).mul_right (ih hγi)

/-- Split `universalPbwBasis R σ (α, β)` into its `i`-coordinate factor `X_i^{α_i} D_i^{β_i}`
times the remaining `i`-erased factors. -/
lemma universalPbwBasis_split_at (i : σ) (α β : σ →₀ ℕ) :
    WeylAlgebra.universalPbwBasis R σ (α, β) =
      (WeylAlgebra.X R i ^ α i * WeylAlgebra.D R i ^ β i) *
        (WeylAlgebra.XMonomial R (α.erase i) * WeylAlgebra.DMonomial R (β.erase i)) := by
  classical
  rw [universalPbwBasis_apply]
  conv_lhs => rw [← Finsupp.single_add_erase i α, ← Finsupp.single_add_erase i β]
  rw [XMonomial_add, XMonomial_single, DMonomial_add, DMonomial_single]
  have hcomm : Commute (WeylAlgebra.XMonomial R (α.erase i)) (WeylAlgebra.D R i ^ β i) :=
    ((commute_D_XMonomial_of_apply_eq_zero (R := R) Finsupp.erase_same).symm).pow_right (β i)
  calc
    (WeylAlgebra.X R i ^ α i * WeylAlgebra.XMonomial R (α.erase i)) *
        (WeylAlgebra.D R i ^ β i * WeylAlgebra.DMonomial R (β.erase i))
      = WeylAlgebra.X R i ^ α i *
          ((WeylAlgebra.XMonomial R (α.erase i) * WeylAlgebra.D R i ^ β i) *
            WeylAlgebra.DMonomial R (β.erase i)) := by simp only [mul_assoc]
    _ = (WeylAlgebra.X R i ^ α i * WeylAlgebra.D R i ^ β i) *
          (WeylAlgebra.XMonomial R (α.erase i) * WeylAlgebra.DMonomial R (β.erase i)) := by
          rw [hcomm.eq]; simp only [mul_assoc]

/-- Left multiplication of a PBW basis monomial by `X R i`. -/
lemma X_mul_universalPbwBasis (i : σ) (α β : σ →₀ ℕ) :
    WeylAlgebra.X R i * WeylAlgebra.universalPbwBasis R σ (α, β) =
      WeylAlgebra.universalPbwBasis R σ (Finsupp.single i 1 + α, β) := by
  rw [universalPbwBasis_apply, universalPbwBasis_apply, XMonomial_add, XMonomial_single_one,
    mul_assoc]

/-- Right multiplication of a PBW basis monomial by `D R i`. -/
lemma universalPbwBasis_mul_D (i : σ) (α β : σ →₀ ℕ) :
    WeylAlgebra.universalPbwBasis R σ (α, β) * WeylAlgebra.D R i =
      WeylAlgebra.universalPbwBasis R σ (α, Finsupp.single i 1 + β) := by
  classical
  rw [universalPbwBasis_split_at i α β, universalPbwBasis_split_at i α (Finsupp.single i 1 + β),
    single_add_apply_same, add_comm 1 (β i), erase_single_add_eq]
  set rest := WeylAlgebra.XMonomial R (α.erase i) * WeylAlgebra.DMonomial R (β.erase i)
  have hcommD : Commute rest (WeylAlgebra.D R i) :=
    ((commute_D_XMonomial_of_apply_eq_zero (R := R) Finsupp.erase_same).symm).mul_left
      ((commute_D_DMonomial i (β.erase i)).symm)
  rw [mul_assoc, hcommD.eq, ← mul_assoc, mul_assoc (WeylAlgebra.X R i ^ α i), ← pow_succ]

/-- Left multiplication of a PBW basis monomial by `D R i`. -/
lemma D_mul_universalPbwBasis (i : σ) (α β : σ →₀ ℕ) :
    WeylAlgebra.D R i * WeylAlgebra.universalPbwBasis R σ (α, β) =
      WeylAlgebra.universalPbwBasis R σ (α, Finsupp.single i 1 + β) +
        (α i : R) •
          WeylAlgebra.universalPbwBasis R σ (Finsupp.single i (α i - 1) + α.erase i, β) := by
  classical
  rw [universalPbwBasis_split_at i α β]
  set rest := WeylAlgebra.XMonomial R (α.erase i) * WeylAlgebra.DMonomial R (β.erase i)
  have hfirst : WeylAlgebra.universalPbwBasis R σ (α, Finsupp.single i 1 + β) =
      (WeylAlgebra.X R i ^ α i * WeylAlgebra.D R i ^ (β i + 1)) * rest := by
    rw [universalPbwBasis_split_at i α (Finsupp.single i 1 + β), single_add_apply_same,
      add_comm 1 (β i), erase_single_add_eq]
  have hsecond : WeylAlgebra.universalPbwBasis R σ (Finsupp.single i (α i - 1) + α.erase i, β) =
      (WeylAlgebra.X R i ^ (α i - 1) * WeylAlgebra.D R i ^ β i) * rest := by
    rw [universalPbwBasis_split_at i (Finsupp.single i (α i - 1) + α.erase i) β,
      single_add_apply_same, Finsupp.erase_same, add_zero, erase_single_add_eq,
      Finsupp.erase_idem]
  rw [hfirst, hsecond, ← mul_assoc (WeylAlgebra.D R i), ← mul_assoc (WeylAlgebra.D R i),
    WeylAlgebra.D_mul_X_pow_self i (α i), add_mul, add_mul, mul_assoc (WeylAlgebra.X R i ^ α i),
    ← pow_succ', ← Nat.cast_smul_eq_nsmul R, smul_mul_assoc, smul_mul_assoc]

end WeylMonomialIdentities

section WeylSuperGrading

/-- Total degree parity `(|α| + |β| : ZMod 2)` of a PBW monomial index `(α, β)`. -/
def pbwParity {σ : Type*} (p : (σ →₀ ℕ) × (σ →₀ ℕ)) : ZMod 2 :=
  (((p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) : ℕ) : ZMod 2)

@[simp] theorem pbwParity_apply {σ : Type*} (α β : σ →₀ ℕ) :
    pbwParity (α, β) = (((α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) : ℕ) : ZMod 2) := by
  rfl

theorem pbwParity_zero {σ : Type*} : pbwParity ((0 : σ →₀ ℕ), (0 : σ →₀ ℕ)) = 0 := by
  simp [pbwParity]

/-- Canonical `ZMod 2`-grading on `WeylAlgebra R σ` assigning odd parity `1` to every coordinate
generator `X R i` and every differential generator `D R i`, defined as the `R`-span of PBW basis
monomials of total degree parity `i : ZMod 2`. -/
noncomputable def weylSuperGrading (R σ : Type*) [CommRing R] (i : ZMod 2) :
    Submodule R (WeylAlgebra R σ) :=
  Submodule.span R {w | ∃ p : (σ →₀ ℕ) × (σ →₀ ℕ),
    pbwParity p = i ∧ WeylAlgebra.universalPbwBasis R σ p = w}

theorem weylSuperGrading_def (R σ : Type*) [CommRing R] (i : ZMod 2) :
    weylSuperGrading R σ i = Submodule.span R {w | ∃ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      pbwParity p = i ∧ WeylAlgebra.universalPbwBasis R σ p = w} := by
  rfl

/-- Every PBW basis monomial `universalPbwBasis R σ p` has parity `pbwParity p`. -/
theorem universalPbwBasis_mem_weylSuperGrading {R σ : Type*} [CommRing R]
    (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    WeylAlgebra.universalPbwBasis R σ p ∈ weylSuperGrading R σ (pbwParity p) :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

/-- Every coordinate generator `X R i` is odd in `weylSuperGrading R σ`. -/
theorem X_mem_weylSuperGrading_one {R σ : Type*} [CommRing R] (i : σ) :
    WeylAlgebra.X R i ∈ weylSuperGrading R σ 1 := by
  have hX : WeylAlgebra.X R i = WeylAlgebra.universalPbwBasis R σ (Finsupp.single i 1, 0) := by
    simp [universalPbwBasis_apply]
  rw [hX]
  exact Submodule.subset_span ⟨(Finsupp.single i 1, 0), by simp, rfl⟩

/-- Every differential generator `D R i` is odd in `weylSuperGrading R σ`. -/
theorem D_mem_weylSuperGrading_one {R σ : Type*} [CommRing R] (i : σ) :
    WeylAlgebra.D R i ∈ weylSuperGrading R σ 1 := by
  have hD : WeylAlgebra.D R i = WeylAlgebra.universalPbwBasis R σ (0, Finsupp.single i 1) := by
    simp [universalPbwBasis_apply]
  rw [hD]
  exact Submodule.subset_span ⟨(0, Finsupp.single i 1), by simp, rfl⟩

/-- Internal `ZMod 2`-decomposition on `WeylAlgebra R σ` along `weylSuperGrading R σ`. -/
noncomputable instance instDecompositionWeylSuperGrading (R σ : Type*) [CommRing R] :
    DirectSum.Decomposition (weylSuperGrading R σ) :=
  decompositionOfBasisPartition (WeylAlgebra.universalPbwBasis R σ) pbwParity
    (weylSuperGrading R σ) (fun g ↦ weylSuperGrading_def R σ g)

private lemma mul_mem_weylSuperGrading_of_gen {R σ : Type*} [CommRing R] (i : σ) (k : ZMod 2)
    {y : WeylAlgebra R σ} (hy : y ∈ weylSuperGrading R σ k) :
    WeylAlgebra.X R i * y ∈ weylSuperGrading R σ (1 + k) ∧
      WeylAlgebra.D R i * y ∈ weylSuperGrading R σ (1 + k) := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hX : weylSuperGrading R σ k ≤
      (weylSuperGrading R σ (1 + k)).comap (LinearMap.mulLeft R (WeylAlgebra.X R i)) := by
    rw [weylSuperGrading_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    change WeylAlgebra.X R i * WeylAlgebra.universalPbwBasis R σ (α, β) ∈
      weylSuperGrading R σ (1 + pbwParity (α, β))
    rw [X_mul_universalPbwBasis]
    have hp : pbwParity (Finsupp.single i 1 + α, β) = 1 + pbwParity (α, β) := by
      simp [pbwParity_apply, finsupp_sum_add_nat, add_assoc]
    exact hp ▸ universalPbwBasis_mem_weylSuperGrading _
  have hD : weylSuperGrading R σ k ≤
      (weylSuperGrading R σ (1 + k)).comap (LinearMap.mulLeft R (WeylAlgebra.D R i)) := by
    rw [weylSuperGrading_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    change WeylAlgebra.D R i * WeylAlgebra.universalPbwBasis R σ (α, β) ∈
      weylSuperGrading R σ (1 + pbwParity (α, β))
    rw [D_mul_universalPbwBasis]
    have hp1 : pbwParity (α, Finsupp.single i 1 + β) = 1 + pbwParity (α, β) := by
      simp only [pbwParity_apply, finsupp_sum_add_nat, finsupp_sum_single_nat, Nat.cast_add,
        Nat.cast_one]
      abel
    refine add_mem (hp1 ▸ universalPbwBasis_mem_weylSuperGrading _) ?_
    rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
    · simp [h0]
    · have hp2 : pbwParity (Finsupp.single i (α i - 1) + α.erase i, β) =
          1 + pbwParity (α, β) := by
        have hnat : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) =
            1 + (((Finsupp.single i (α i - 1) + α.erase i).sum fun _ n ↦ n) +
              (β.sum fun _ n ↦ n)) := by
          rw [finsupp_sum_eq_add_erase i α, finsupp_sum_add_nat, finsupp_sum_single_nat]
          omega
        rw [pbwParity_apply, pbwParity_apply, hnat]
        push_cast
        rw [← add_assoc, h11, zero_add]
      exact Submodule.smul_mem _ _ (hp2 ▸ universalPbwBasis_mem_weylSuperGrading _)
  exact ⟨hX hy, hD hy⟩

/-- `WeylAlgebra R σ` is a `ZMod 2`-graded `R`-algebra along `weylSuperGrading R σ`. -/
noncomputable instance instGradedAlgebraWeylSuperGrading (R σ : Type*) [CommRing R] :
    GradedAlgebra (weylSuperGrading R σ) :=
  { instDecompositionWeylSuperGrading R σ with
    one_mem := by
      have h1 : (1 : WeylAlgebra R σ) = WeylAlgebra.universalPbwBasis R σ (0, 0) := by
        simp [universalPbwBasis_apply]
      rw [h1]
      exact pbwParity_zero ▸ universalPbwBasis_mem_weylSuperGrading (0, 0)
    mul_mem := fun {p q x y} hx hy ↦ by
      have hXpow : ∀ (i : σ) (d : ℕ) (k : ZMod 2) (z : WeylAlgebra R σ),
          z ∈ weylSuperGrading R σ k →
            WeylAlgebra.X R i ^ d * z ∈ weylSuperGrading R σ ((d : ZMod 2) + k) := by
        intro i d
        induction d with
        | zero => intro k z hz; simpa using hz
        | succ d ih =>
          intro k z hz
          rw [pow_succ', mul_assoc, Nat.cast_add, Nat.cast_one, add_comm (d : ZMod 2) 1, add_assoc]
          exact (mul_mem_weylSuperGrading_of_gen i _ (ih k z hz)).1
      have hDpow : ∀ (i : σ) (d : ℕ) (k : ZMod 2) (z : WeylAlgebra R σ),
          z ∈ weylSuperGrading R σ k →
            WeylAlgebra.D R i ^ d * z ∈ weylSuperGrading R σ ((d : ZMod 2) + k) := by
        intro i d
        induction d with
        | zero => intro k z hz; simpa using hz
        | succ d ih =>
          intro k z hz
          rw [pow_succ', mul_assoc, Nat.cast_add, Nat.cast_one, add_comm (d : ZMod 2) 1, add_assoc]
          exact (mul_mem_weylSuperGrading_of_gen i _ (ih k z hz)).2
      have hXmon : ∀ (α : σ →₀ ℕ) (k : ZMod 2) (z : WeylAlgebra R σ),
          z ∈ weylSuperGrading R σ k →
            WeylAlgebra.XMonomial R α * z ∈
              weylSuperGrading R σ (((α.sum fun _ n ↦ n : ℕ) : ZMod 2) + k) := by
        classical
        intro α
        induction α using Finsupp.induction with
        | zero => intro k z hz; simpa [XMonomial_zero] using hz
        | single_add i d α _ _ ih =>
          intro k z hz
          rw [XMonomial_add, XMonomial_single, mul_assoc, finsupp_sum_add_nat,
            finsupp_sum_single_nat, Nat.cast_add, add_assoc]
          exact hXpow i d _ _ (ih k z hz)
      have hDmon : ∀ (β : σ →₀ ℕ) (k : ZMod 2) (z : WeylAlgebra R σ),
          z ∈ weylSuperGrading R σ k →
            WeylAlgebra.DMonomial R β * z ∈
              weylSuperGrading R σ (((β.sum fun _ n ↦ n : ℕ) : ZMod 2) + k) := by
        classical
        intro β
        induction β using Finsupp.induction with
        | zero => intro k z hz; simpa [DMonomial_zero] using hz
        | single_add i d β _ _ ih =>
          intro k z hz
          rw [DMonomial_add, DMonomial_single, mul_assoc, finsupp_sum_add_nat,
            finsupp_sum_single_nat, Nat.cast_add, add_assoc]
          exact hDpow i d _ _ (ih k z hz)
      have hle : weylSuperGrading R σ p ≤
          (weylSuperGrading R σ (p + q)).comap (LinearMap.mulRight R y) := by
        rw [weylSuperGrading_def, Submodule.span_le]
        rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
        change WeylAlgebra.universalPbwBasis R σ (α, β) * y ∈
          weylSuperGrading R σ (pbwParity (α, β) + q)
        rw [universalPbwBasis_apply, mul_assoc, pbwParity_apply, Nat.cast_add, add_assoc]
        exact hXmon α _ _ (hDmon β q y hy)
      exact hle hx }

end WeylSuperGrading

/-! ### Weight grading on $W_1$ and Lebedev's `1 / (x + 1)` supertrace (`\label{Le}`, L343–388) -/

section LebedevWeyl1

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

/-- Weight `(a : ℤ) - (b : ℤ)` of a 1-variable PBW monomial `(a, b)` on `WeylAlgebra R Unit`,
where `wht(X) = 1` and `wht(D) = -1` (`main.tex`, line 343). -/
def pbwWeight1 (p : (Unit →₀ ℕ) × (Unit →₀ ℕ)) : ℤ :=
  (p.1 () : ℤ) - (p.2 () : ℤ)

@[simp] theorem pbwWeight1_apply (α β : Unit →₀ ℕ) :
    pbwWeight1 (α, β) = (α () : ℤ) - (β () : ℤ) := by
  rfl

theorem pbwWeight1_zero : pbwWeight1 ((0 : Unit →₀ ℕ), (0 : Unit →₀ ℕ)) = 0 := by
  simp [pbwWeight1]

/-- `ℤ`-weight grading on `WeylAlgebra R Unit` assigning weight `m` to the `R`-span of PBW basis
monomials `X^a D^b` with `(a : ℤ) - (b : ℤ) = m`. -/
noncomputable def weylWeightGrading1 (R : Type*) [CommRing R] (m : ℤ) :
    Submodule R (WeylAlgebra R Unit) :=
  Submodule.span R {w | ∃ p : (Unit →₀ ℕ) × (Unit →₀ ℕ),
    pbwWeight1 p = m ∧ WeylAlgebra.universalPbwBasis R Unit p = w}

theorem weylWeightGrading1_def (R : Type*) [CommRing R] (m : ℤ) :
    weylWeightGrading1 R m = Submodule.span R {w | ∃ p : (Unit →₀ ℕ) × (Unit →₀ ℕ),
      pbwWeight1 p = m ∧ WeylAlgebra.universalPbwBasis R Unit p = w} := by
  rfl

theorem universalPbwBasis_mem_weylWeightGrading1 {R : Type*} [CommRing R]
    (p : (Unit →₀ ℕ) × (Unit →₀ ℕ)) :
    WeylAlgebra.universalPbwBasis R Unit p ∈ weylWeightGrading1 R (pbwWeight1 p) :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

theorem X_pow_mul_D_pow_eq_universalPbwBasis1 {R : Type*} [CommRing R] (a b : ℕ) :
    WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ b =
      WeylAlgebra.universalPbwBasis R Unit (Finsupp.single () a, Finsupp.single () b) := by
  rw [universalPbwBasis_apply, XMonomial_single, DMonomial_single]

theorem X_pow_mul_D_pow_mem_weylWeightGrading1 {R : Type*} [CommRing R] (a b : ℕ) :
    WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ b ∈
      weylWeightGrading1 R ((a : ℤ) - (b : ℤ)) := by
  rw [X_pow_mul_D_pow_eq_universalPbwBasis1]
  exact Submodule.subset_span
    ⟨(Finsupp.single () a, Finsupp.single () b), by simp, rfl⟩

theorem X_mem_weylWeightGrading1 {R : Type*} [CommRing R] :
    WeylAlgebra.X R () ∈ weylWeightGrading1 R 1 := by
  simpa using X_pow_mul_D_pow_mem_weylWeightGrading1 (R := R) 1 0

theorem D_mem_weylWeightGrading1 {R : Type*} [CommRing R] :
    WeylAlgebra.D R () ∈ weylWeightGrading1 R (-1) := by
  simpa using X_pow_mul_D_pow_mem_weylWeightGrading1 (R := R) 0 1

/-- Internal `ℤ`-weight decomposition on `WeylAlgebra R Unit`. -/
noncomputable instance instDecompositionWeylWeightGrading1 (R : Type*) [CommRing R] :
    DirectSum.Decomposition (weylWeightGrading1 R) :=
  decompositionOfBasisPartition (WeylAlgebra.universalPbwBasis R Unit) pbwWeight1
    (weylWeightGrading1 R) (fun m ↦ weylWeightGrading1_def R m)

private lemma finsupp_unit_eq_single (α : Unit →₀ ℕ) : α = Finsupp.single () (α ()) := by
  ext
  simp

private lemma mul_mem_weylWeightGrading1_of_gen {R : Type*} [CommRing R] (m : ℤ)
    {y : WeylAlgebra R Unit} (hy : y ∈ weylWeightGrading1 R m) :
    WeylAlgebra.X R () * y ∈ weylWeightGrading1 R (1 + m) ∧
      WeylAlgebra.D R () * y ∈ weylWeightGrading1 R (-1 + m) := by
  have hX : weylWeightGrading1 R m ≤
      (weylWeightGrading1 R (1 + m)).comap (LinearMap.mulLeft R (WeylAlgebra.X R ())) := by
    rw [weylWeightGrading1_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    change WeylAlgebra.X R () * WeylAlgebra.universalPbwBasis R Unit (α, β) ∈
      weylWeightGrading1 R (1 + pbwWeight1 (α, β))
    rw [X_mul_universalPbwBasis]
    have hw : pbwWeight1 (Finsupp.single () 1 + α, β) = 1 + pbwWeight1 (α, β) := by
      simp only [pbwWeight1_apply, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
        Nat.cast_one]
      ring
    exact hw ▸ universalPbwBasis_mem_weylWeightGrading1 _
  have hD : weylWeightGrading1 R m ≤
      (weylWeightGrading1 R (-1 + m)).comap (LinearMap.mulLeft R (WeylAlgebra.D R ())) := by
    rw [weylWeightGrading1_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    change WeylAlgebra.D R () * WeylAlgebra.universalPbwBasis R Unit (α, β) ∈
      weylWeightGrading1 R (-1 + pbwWeight1 (α, β))
    rw [D_mul_universalPbwBasis]
    have hw1 : pbwWeight1 (α, Finsupp.single () 1 + β) = -1 + pbwWeight1 (α, β) := by
      simp only [pbwWeight1_apply, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
        Nat.cast_one]
      ring
    refine add_mem (hw1 ▸ universalPbwBasis_mem_weylWeightGrading1 _) ?_
    rcases Nat.eq_zero_or_pos (α ()) with h0 | hpos
    · simp [h0]
    · have hw2 : pbwWeight1 (Finsupp.single () (α () - 1) + α.erase (), β) =
          -1 + pbwWeight1 (α, β) := by
        simp only [pbwWeight1_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.erase_same, add_zero]
        omega
      exact Submodule.smul_mem _ _ (hw2 ▸ universalPbwBasis_mem_weylWeightGrading1 _)
  exact ⟨hX hy, hD hy⟩

/-- `WeylAlgebra R Unit` is a `ℤ`-graded `R`-algebra along `weylWeightGrading1 R`. -/
noncomputable instance instGradedAlgebraWeylWeightGrading1 (R : Type*) [CommRing R] :
    GradedAlgebra (weylWeightGrading1 R) :=
  { instDecompositionWeylWeightGrading1 R with
    one_mem := by
      have h1 : (1 : WeylAlgebra R Unit) = WeylAlgebra.universalPbwBasis R Unit (0, 0) := by
        simp [universalPbwBasis_apply]
      rw [h1]
      exact pbwWeight1_zero ▸ universalPbwBasis_mem_weylWeightGrading1 (0, 0)
    mul_mem := fun {p q x y} hx hy ↦ by
      have hXpow : ∀ (a : ℕ) (m : ℤ) (z : WeylAlgebra R Unit),
          z ∈ weylWeightGrading1 R m →
            WeylAlgebra.X R () ^ a * z ∈ weylWeightGrading1 R ((a : ℤ) + m) := by
        intro a
        induction a with
        | zero => intro m z hz; simpa using hz
        | succ a ih =>
          intro m z hz
          rw [pow_succ', mul_assoc, Nat.cast_add, Nat.cast_one, add_comm (a : ℤ) 1, add_assoc]
          exact (mul_mem_weylWeightGrading1_of_gen _ (ih m z hz)).1
      have hDpow : ∀ (b : ℕ) (m : ℤ) (z : WeylAlgebra R Unit),
          z ∈ weylWeightGrading1 R m →
            WeylAlgebra.D R () ^ b * z ∈ weylWeightGrading1 R (-(b : ℤ) + m) := by
        intro b
        induction b with
        | zero => intro m z hz; simpa using hz
        | succ b ih =>
          intro m z hz
          rw [pow_succ', mul_assoc, Nat.cast_add, Nat.cast_one, neg_add_rev, add_assoc]
          exact (mul_mem_weylWeightGrading1_of_gen _ (ih m z hz)).2
      have hle : weylWeightGrading1 R p ≤
          (weylWeightGrading1 R (p + q)).comap (LinearMap.mulRight R y) := by
        rw [weylWeightGrading1_def, Submodule.span_le]
        rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
        change WeylAlgebra.universalPbwBasis R Unit (α, β) * y ∈
          weylWeightGrading1 R (pbwWeight1 (α, β) + q)
        rw [finsupp_unit_eq_single α, finsupp_unit_eq_single β,
          ← X_pow_mul_D_pow_eq_universalPbwBasis1, mul_assoc]
        have heq : (α () : ℤ) + (-(β () : ℤ) + q) =
            pbwWeight1 (Finsupp.single () (α ()), Finsupp.single () (β ())) + q := by
          simp only [pbwWeight1_apply, Finsupp.single_eq_same]; ring
        exact heq ▸ hXpow (α ()) _ _ (hDpow (β ()) q y hy)
      exact hle hx }

/-- Homogeneous weight-`m` projection `WeylAlgebra R Unit →ₗ[R] WeylAlgebra R Unit`. -/
noncomputable def weylWeightProj1 (R : Type*) [CommRing R] (m : ℤ) :
    WeylAlgebra R Unit →ₗ[R] WeylAlgebra R Unit :=
  (weylWeightGrading1 R m).subtype.comp
    ((DFinsupp.lapply m).comp (DirectSum.decomposeLinearEquiv (weylWeightGrading1 R)).toLinearMap)

theorem weylWeightProj1_of_mem_same {R : Type*} [CommRing R] {m : ℤ} {w : WeylAlgebra R Unit}
    (hw : w ∈ weylWeightGrading1 R m) : weylWeightProj1 R m w = w :=
  DirectSum.decompose_of_mem_same (weylWeightGrading1 R) hw

theorem weylWeightProj1_of_mem_ne {R : Type*} [CommRing R] {m n : ℤ} {w : WeylAlgebra R Unit}
    (hw : w ∈ weylWeightGrading1 R m) (hmn : m ≠ n) : weylWeightProj1 R n w = 0 :=
  DirectSum.decompose_of_mem_ne (weylWeightGrading1 R) hw hmn

/-- Coordinate multiplication by `x = T 1 - 1` on `LaurentPolynomial R` in shifted variable
`T = x + 1`. -/
noncomputable def shiftedLaurentMulX (R : Type*) [CommRing R] :
    Module.End R (LaurentPolynomial R) :=
  LinearMap.mulLeft R (LaurentPolynomial.T 1 - 1)

@[simp] theorem shiftedLaurentMulX_apply (R : Type*) [CommRing R] (f : LaurentPolynomial R) :
    shiftedLaurentMulX R f = (LaurentPolynomial.T 1 - 1) * f := by
  rfl

/-- In shifted variable `T = x + 1` on `LaurentPolynomial R`, multiplication by `T 1 - 1` and
`LaurentPolynomial.derivative` satisfy the Weyl relation `[d/dT, T - 1] = 1`. -/
theorem isWeylPair_shiftedLaurent (R : Type*) [CommRing R] :
    IsWeylPair (fun _ : Unit ↦ shiftedLaurentMulX R)
      (fun _ : Unit ↦ LaurentPolynomial.derivative) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim,
    fun _ ↦ LinearMap.ext fun f ↦ ?_⟩
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, shiftedLaurentMulX_apply,
    LaurentPolynomial.derivative_mul, map_sub, LaurentPolynomial.derivative_T, Int.cast_one,
    one_mul, sub_self, LaurentPolynomial.T_zero, LaurentPolynomial.derivative_one, sub_zero,
    add_comm]

/-- Canonical `R`-algebra representation of `WeylAlgebra R Unit` on `LaurentPolynomial R` in
shifted variable `T = x + 1` (`X ↦ (T - 1) * ·`, `D ↦ d/dT`). -/
noncomputable def shiftedLaurentAction (R : Type*) [CommRing R] :
    WeylAlgebra R Unit →ₐ[R] Module.End R (LaurentPolynomial R) :=
  WeylAlgebra.lift R ⟨(fun _ ↦ shiftedLaurentMulX R, fun _ ↦ LaurentPolynomial.derivative),
    isWeylPair_shiftedLaurent R⟩

@[simp] theorem shiftedLaurentAction_X (R : Type*) [CommRing R] :
    shiftedLaurentAction R (WeylAlgebra.X R ()) = shiftedLaurentMulX R :=
  WeylAlgebra.lift_X _ ()

@[simp] theorem shiftedLaurentAction_D (R : Type*) [CommRing R] :
    shiftedLaurentAction R (WeylAlgebra.D R ()) = LaurentPolynomial.derivative :=
  WeylAlgebra.lift_D _ ()

/-- Evaluation of `LaurentPolynomial R` (in `T = x + 1`) at `x = 1` (`T = 2`), bundled as an
`R`-algebra homomorphism when `2` is invertible in `R`. -/
noncomputable def evalAtXEqOneAlgHom (R : Type*) [CommRing R] [Invertible (2 : R)] :
    LaurentPolynomial R →ₐ[R] R :=
  { LaurentPolynomial.eval₂ (RingHom.id R) (unitOfInvertible (2 : R)) with
    commutes' := fun r ↦ by
      change LaurentPolynomial.eval₂ (RingHom.id R) (unitOfInvertible (2 : R))
        (LaurentPolynomial.C r) = r
      simp }

@[simp] theorem evalAtXEqOneAlgHom_C (R : Type*) [CommRing R] [Invertible (2 : R)] (r : R) :
    evalAtXEqOneAlgHom R (LaurentPolynomial.C r) = r :=
  (evalAtXEqOneAlgHom R).commutes r

@[simp] theorem evalAtXEqOneAlgHom_T_sub_one (R : Type*) [CommRing R] [Invertible (2 : R)] :
    evalAtXEqOneAlgHom R (LaurentPolynomial.T 1 - 1) = 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id R) (unitOfInvertible (2 : R))
    (LaurentPolynomial.T (1 : ℕ) - 1) = 1
  rw [map_sub, map_one, LaurentPolynomial.eval₂_T_n, pow_one]
  change (2 : R) - 1 = 1
  ring

@[simp] theorem evalAtXEqOneAlgHom_T_neg_nat (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) :
    evalAtXEqOneAlgHom R (LaurentPolynomial.T (-(n : ℤ))) = (⅟(2 : R)) ^ n := by
  change LaurentPolynomial.eval₂ (RingHom.id R) (unitOfInvertible (2 : R))
    (LaurentPolynomial.T (-(n : ℤ))) = (⅟(2 : R)) ^ n
  rw [LaurentPolynomial.eval₂_T_neg_n]
  rfl

/-- The linear functional `P ↦ (P(1 / (x + 1)))|_{x = 1}` on `WeylAlgebra R Unit`, realized via
`shiftedLaurentAction R` applied to `T (-1) = 1 / (x + 1)` and evaluated at `T = 2` (`x = 1`). -/
noncomputable def lebedevEvalAtOne (R : Type*) [CommRing R] [Invertible (2 : R)] :
    WeylAlgebra R Unit →ₗ[R] R :=
  (evalAtXEqOneAlgHom R).toLinearMap.comp
    ((LinearMap.applyₗ (LaurentPolynomial.T (-1) : LaurentPolynomial R)).comp
      (shiftedLaurentAction R).toLinearMap)

theorem lebedevEvalAtOne_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (P : WeylAlgebra R Unit) :
    lebedevEvalAtOne R P =
      evalAtXEqOneAlgHom R (shiftedLaurentAction R P (LaurentPolynomial.T (-1))) := by
  rfl

/-- **Lebedev's supertrace functional on $W_1$** (`main.tex`, Section 5.2, line 345):
`T(P) = (P(1 / (x + 1)))|_{x = 1}` if `wht(P) = 0`, and `0` if `wht(P) ≠ 0`. -/
noncomputable def lebedevSupertrace1 (R : Type*) [CommRing R] [Invertible (2 : R)] :
    WeylAlgebra R Unit →ₗ[R] R :=
  (lebedevEvalAtOne R).comp (weylWeightProj1 R 0)

theorem lebedevSupertrace1_of_mem_weight_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R 0) :
    lebedevSupertrace1 R P = lebedevEvalAtOne R P := by
  rw [lebedevSupertrace1, LinearMap.comp_apply, weylWeightProj1_of_mem_same hP]

theorem lebedevSupertrace1_of_mem_weight_ne_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    {m : ℤ} (hm : m ≠ 0) {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R m) :
    lebedevSupertrace1 R P = 0 := by
  rw [lebedevSupertrace1, LinearMap.comp_apply, weylWeightProj1_of_mem_ne hP hm, map_zero]

private lemma derivative_pow_T_neg_one (R : Type*) [CommRing R] (b : ℕ) :
    ((LaurentPolynomial.derivative : Module.End R (LaurentPolynomial R)) ^ b)
        (LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C ((-1 : R) ^ b * (b.factorial : R)) *
        LaurentPolynomial.T (-((b + 1 : ℕ) : ℤ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LaurentPolynomial.derivative_C_mul_T]
    have hpow : -((b + 1 : ℕ) : ℤ) - 1 = -((b + 1 + 1 : ℕ) : ℤ) := by omega
    rw [hpow]
    congr 2
    push_cast [Nat.factorial_succ, pow_succ]
    ring

private lemma mulLeft_pow_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : A) (a : ℕ) (f : A) :
    ((LinearMap.mulLeft R u : Module.End R A) ^ a) f = u ^ a * f := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

/-- Closed-form monomial evaluation of `lebedevSupertrace1 R` on `X^a D^b` (`main.tex`, L358). -/
theorem lebedevSupertrace1_X_pow_mul_D_pow (R : Type*) [CommRing R] [Invertible (2 : R)]
    (a b : ℕ) :
    lebedevSupertrace1 R (WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ b) =
      if a = b then (-1 : R) ^ a * (a.factorial : R) * (⅟(2 : R)) ^ (a + 1) else 0 := by
  by_cases hab : a = b
  · subst hab
    have hw : WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ a ∈ weylWeightGrading1 R 0 := by
      simpa [sub_self] using X_pow_mul_D_pow_mem_weylWeightGrading1 (R := R) a a
    simp only [↓reduceIte]
    rw [lebedevSupertrace1_of_mem_weight_zero hw, lebedevEvalAtOne_apply, map_mul,
      mul_apply_eq_comp, map_pow, map_pow, shiftedLaurentAction_X, shiftedLaurentAction_D,
      derivative_pow_T_neg_one, shiftedLaurentMulX, mulLeft_pow_apply, map_mul, map_mul,
      map_pow, evalAtXEqOneAlgHom_T_sub_one, one_pow, one_mul, evalAtXEqOneAlgHom_C,
      evalAtXEqOneAlgHom_T_neg_nat]
  · have hm : ((a : ℤ) - (b : ℤ)) ≠ 0 := by omega
    simp only [hab, ↓reduceIte]
    exact lebedevSupertrace1_of_mem_weight_ne_zero hm
      (X_pow_mul_D_pow_mem_weylWeightGrading1 a b)

/-- On the identity operator `1 : WeylAlgebra R Unit`, `lebedevSupertrace1 R 1 = ⅟(2 : R)`
(`main.tex`, line 376). -/
@[simp] theorem lebedevSupertrace1_one (R : Type*) [CommRing R] [Invertible (2 : R)] :
    lebedevSupertrace1 R 1 = ⅟(2 : R) := by
  simpa using lebedevSupertrace1_X_pow_mul_D_pow R 0 0

/-- **Lebedev's Case 1 on monomials** (`main.tex`, lines 355–361): for `P = X^{n+1} D^n` and
`Q = D`, `T(PQ) = -(-⅟2)^{n+2} (n+1)!` and `T(QP) = (-⅟2)^{n+2} (n+1)!`. -/
theorem lebedevSupertrace1_case1_monomial (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    let P := WeylAlgebra.X R () ^ (n + 1) * WeylAlgebra.D R () ^ n
    let Q := WeylAlgebra.D R ()
    lebedevSupertrace1 R (P * Q) = -((-⅟(2 : R)) ^ (n + 2) * ((n + 1).factorial : R)) ∧
      lebedevSupertrace1 R (Q * P) = (-⅟(2 : R)) ^ (n + 2) * ((n + 1).factorial : R) := by
  dsimp only
  have hPQ : (WeylAlgebra.X R () ^ (n + 1) * WeylAlgebra.D R () ^ n) * WeylAlgebra.D R () =
      WeylAlgebra.X R () ^ (n + 1) * WeylAlgebra.D R () ^ (n + 1) := by
    rw [mul_assoc, ← pow_succ]
  have hQP : WeylAlgebra.D R () * (WeylAlgebra.X R () ^ (n + 1) * WeylAlgebra.D R () ^ n) =
      WeylAlgebra.X R () ^ (n + 1) * WeylAlgebra.D R () ^ (n + 1) +
        (((n + 1 : ℕ) : R)) • (WeylAlgebra.X R () ^ n * WeylAlgebra.D R () ^ n) := by
    rw [← mul_assoc, WeylAlgebra.D_mul_X_pow_self () (n + 1), Nat.add_sub_cancel, add_mul,
      mul_assoc, ← pow_succ', ← Nat.cast_smul_eq_nsmul R, smul_mul_assoc]
  have hnegpow : (-⅟(2 : R)) ^ (n + 2) = (-1 : R) ^ n * (⅟(2 : R)) ^ (n + 2) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_add (-1 : R) n 2]
    ring
  refine ⟨?_, ?_⟩
  · rw [hPQ, lebedevSupertrace1_X_pow_mul_D_pow]
    simp only [↓reduceIte, hnegpow]
    ring
  · rw [hQP, map_add, map_smul, lebedevSupertrace1_X_pow_mul_D_pow,
      lebedevSupertrace1_X_pow_mul_D_pow]
    simp only [↓reduceIte, smul_eq_mul, hnegpow, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    calc
      (-1 : R) ^ (n + 1) * (((n : R) + 1) * (n.factorial : R)) * (⅟(2 : R)) ^ (n + 2) +
          ((n : R) + 1) * ((-1 : R) ^ n * (n.factorial : R) * (⅟(2 : R)) ^ (n + 1))
        = (-1 : R) ^ n * (((n : R) + 1) * (n.factorial : R)) * (⅟(2 : R)) ^ (n + 1) *
            (-(⅟(2 : R)) + 1) := by ring
      _ = (-1 : R) ^ n * (((n : R) + 1) * (n.factorial : R)) * (⅟(2 : R)) ^ (n + 1) *
            (2 * ⅟(2 : R) - ⅟(2 : R)) := by rw [mul_invOf_self]; ring
      _ = (-1 : R) ^ n * (⅟(2 : R)) ^ (n + 2) * (((n : R) + 1) * (n.factorial : R)) := by ring

/-- **Lebedev's Case 1** (`main.tex`, lines 364–365): for every operator `P` of weight `1`,
`T(P * D) = -T(D * P)`. -/
theorem lebedevSupertrace1_case1 {R : Type*} [CommRing R] [Invertible (2 : R)]
    {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R 1) :
    lebedevSupertrace1 R (P * WeylAlgebra.D R ()) =
      -lebedevSupertrace1 R (WeylAlgebra.D R () * P) := by
  let f : WeylAlgebra R Unit →ₗ[R] R :=
    (lebedevSupertrace1 R).comp (LinearMap.mulRight R (WeylAlgebra.D R ())) +
      (lebedevSupertrace1 R).comp (LinearMap.mulLeft R (WeylAlgebra.D R ()))
  have hle : weylWeightGrading1 R 1 ≤ LinearMap.ker f := by
    rw [weylWeightGrading1_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, hw, rfl⟩
    have ha : α () = β () + 1 := by simp only [pbwWeight1_apply] at hw; omega
    rw [finsupp_unit_eq_single α, finsupp_unit_eq_single β, ha,
      ← X_pow_mul_D_pow_eq_universalPbwBasis1]
    rcases lebedevSupertrace1_case1_monomial R (β ()) with ⟨h1, h2⟩
    change lebedevSupertrace1 R
        ((WeylAlgebra.X R () ^ (β () + 1) * WeylAlgebra.D R () ^ β ()) * WeylAlgebra.D R ()) +
      lebedevSupertrace1 R
        (WeylAlgebra.D R () * (WeylAlgebra.X R () ^ (β () + 1) * WeylAlgebra.D R () ^ β ())) = 0
    rw [h1, h2, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (hle hP)

/-- Every operator `P` of negative weight annihilates the constant function `1` in
`LaurentPolynomial R` (`main.tex`, line 372: "`P(1) = 0` because `wht(P) < 0`"). -/
theorem shiftedLaurentAction_one_eq_zero_of_neg_weight {R : Type*} [CommRing R] {m : ℤ}
    (hm : m < 0) {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R m) :
    shiftedLaurentAction R P 1 = 0 := by
  let ev1 : WeylAlgebra R Unit →ₗ[R] LaurentPolynomial R :=
    (LinearMap.applyₗ (1 : LaurentPolynomial R)).comp (shiftedLaurentAction R).toLinearMap
  have hle : weylWeightGrading1 R m ≤ LinearMap.ker ev1 := by
    rw [weylWeightGrading1_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    have hb : 1 ≤ β () := by simp only [pbwWeight1_apply] at hm; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hb)
    let a := α ()
    rw [finsupp_unit_eq_single α, finsupp_unit_eq_single β, hk,
      ← X_pow_mul_D_pow_eq_universalPbwBasis1]
    change shiftedLaurentAction R
      (WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ (k + 1)) 1 = 0
    rw [map_mul, pow_succ, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      shiftedLaurentAction_D, LaurentPolynomial.derivative_one, map_zero, map_zero]
  exact hle hP

/-- **Lebedev's Case 2** (`main.tex`, lines 366–372): for every operator `P` of weight `-1`,
`T(X * P) = (P(1/(x + 1)))|_{x = 1}` and `T(P * X) = -(P(1/(x + 1)))|_{x = 1}`. -/
theorem lebedevSupertrace1_case2 {R : Type*} [CommRing R] [Invertible (2 : R)]
    {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R (-1)) :
    lebedevSupertrace1 R (WeylAlgebra.X R () * P) = lebedevEvalAtOne R P ∧
      lebedevSupertrace1 R (P * WeylAlgebra.X R ()) = -lebedevEvalAtOne R P := by
  have hwXP : WeylAlgebra.X R () * P ∈ weylWeightGrading1 R 0 := by
    simpa using SetLike.mul_mem_graded (X_mem_weylWeightGrading1 (R := R)) hP
  have hwPX : P * WeylAlgebra.X R () ∈ weylWeightGrading1 R 0 := by
    simpa using SetLike.mul_mem_graded hP (X_mem_weylWeightGrading1 (R := R))
  refine ⟨?_, ?_⟩
  · rw [lebedevSupertrace1_of_mem_weight_zero hwXP, lebedevEvalAtOne_apply, map_mul,
      mul_apply_eq_comp, shiftedLaurentAction_X, shiftedLaurentMulX_apply, map_mul,
      evalAtXEqOneAlgHom_T_sub_one, one_mul, ← lebedevEvalAtOne_apply]
  · have hXT : shiftedLaurentMulX R (LaurentPolynomial.T (-1)) =
        1 - LaurentPolynomial.T (-1) := by
      rw [shiftedLaurentMulX_apply, sub_mul, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero]
    rw [lebedevSupertrace1_of_mem_weight_zero hwPX, lebedevEvalAtOne_apply, map_mul,
      mul_apply_eq_comp, shiftedLaurentAction_X, hXT, map_sub,
      shiftedLaurentAction_one_eq_zero_of_neg_weight (by omega) hP, zero_sub, map_neg,
      ← lebedevEvalAtOne_apply]

private lemma lebedevSupertrace1_mul_D {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A : WeylAlgebra R Unit) :
    lebedevSupertrace1 R (A * WeylAlgebra.D R ()) =
      -lebedevSupertrace1 R (WeylAlgebra.D R () * A) := by
  induction A using DirectSum.Decomposition.inductionOn (weylWeightGrading1 R) with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, map_add, map_add, neg_add, hu, hv]
  | @homogeneous m a =>
    by_cases hm : m = 1
    · subst hm; exact lebedevSupertrace1_case1 a.2
    · rw [lebedevSupertrace1_of_mem_weight_ne_zero (by omega)
          (SetLike.mul_mem_graded a.2 D_mem_weylWeightGrading1),
        lebedevSupertrace1_of_mem_weight_ne_zero (by omega)
          (SetLike.mul_mem_graded D_mem_weylWeightGrading1 a.2), neg_zero]

private lemma lebedevSupertrace1_mul_X {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A : WeylAlgebra R Unit) :
    lebedevSupertrace1 R (A * WeylAlgebra.X R ()) =
      -lebedevSupertrace1 R (WeylAlgebra.X R () * A) := by
  induction A using DirectSum.Decomposition.inductionOn (weylWeightGrading1 R) with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, map_add, map_add, neg_add, hu, hv]
  | @homogeneous m a =>
    by_cases hm : m = -1
    · subst hm; rcases lebedevSupertrace1_case2 a.2 with ⟨hXP, hPX⟩; rw [hPX, hXP]
    · rw [lebedevSupertrace1_of_mem_weight_ne_zero (by omega)
          (SetLike.mul_mem_graded a.2 X_mem_weylWeightGrading1),
        lebedevSupertrace1_of_mem_weight_ne_zero (by omega)
          (SetLike.mul_mem_graded X_mem_weylWeightGrading1 a.2), neg_zero]

private lemma lebedevSupertrace1_mul_X_pow {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A : WeylAlgebra R Unit) (c : ℕ) :
    lebedevSupertrace1 R (A * WeylAlgebra.X R () ^ c) =
      (-1 : ℤ) ^ c • lebedevSupertrace1 R (WeylAlgebra.X R () ^ c * A) := by
  induction c generalizing A with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ← mul_assoc, lebedevSupertrace1_mul_X, ← mul_assoc (WeylAlgebra.X R ()),
      ih (WeylAlgebra.X R () * A), ← mul_assoc, ← pow_succ, pow_succ (-1 : ℤ), mul_neg_one,
      neg_zsmul]

private lemma lebedevSupertrace1_mul_D_pow {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A : WeylAlgebra R Unit) (d : ℕ) :
    lebedevSupertrace1 R (A * WeylAlgebra.D R () ^ d) =
      (-1 : ℤ) ^ d • lebedevSupertrace1 R (WeylAlgebra.D R () ^ d * A) := by
  induction d generalizing A with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, lebedevSupertrace1_mul_D, ← mul_assoc (WeylAlgebra.D R ()),
      ih (WeylAlgebra.D R () * A), ← mul_assoc, ← pow_succ, pow_succ (-1 : ℤ), mul_neg_one,
      neg_zsmul]

private lemma lebedevSupertrace1_eq_zero_of_odd {R : Type*} [CommRing R] [Invertible (2 : R)]
    {x : WeylAlgebra R Unit} (hx : x ∈ weylSuperGrading R Unit 1) :
    lebedevSupertrace1 R x = 0 := by
  have hle : weylSuperGrading R Unit 1 ≤ LinearMap.ker (lebedevSupertrace1 R) := by
    rw [weylSuperGrading_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, hp, rfl⟩
    rw [finsupp_unit_eq_single α, finsupp_unit_eq_single β,
      ← X_pow_mul_D_pow_eq_universalPbwBasis1]
    change lebedevSupertrace1 R (WeylAlgebra.X R () ^ α () * WeylAlgebra.D R () ^ β ()) = 0
    rw [lebedevSupertrace1_X_pow_mul_D_pow]
    have hne : α () ≠ β () := by
      rintro heq
      have hpar : pbwParity (α, β) = 0 := by
        rw [pbwParity_apply, finsupp_unit_eq_single α, finsupp_unit_eq_single β, heq,
          finsupp_sum_single_nat, ← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hpar] at hp
      exact absurd hp (by decide)
    simp only [hne, ↓reduceIte]
  exact hle hx

/-- **Lebedev's Lemma for $n = 1$** (`main.tex`, lines 343–376):
`lebedevSupertrace1 R` is an even supertrace on `(WeylAlgebra R Unit, weylSuperGrading R Unit)`. -/
theorem lebedevSupertrace1_isEvenSupertrace (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsEvenSupertrace (weylSuperGrading R Unit) (lebedevSupertrace1 R) := by
  refine ⟨?_, fun _ hx ↦ lebedevSupertrace1_eq_zero_of_odd hx⟩
  rw [isSupertrace_ofGradedAlgebra_iff (weylSuperGrading R Unit)]
  intro i j x hx y hy
  by_cases hij : i + j = 1
  · rw [lebedevSupertrace1_eq_zero_of_odd (hij ▸ SetLike.mul_mem_graded hx hy),
      lebedevSupertrace1_eq_zero_of_odd
        ((add_comm j i).trans hij ▸ SetLike.mul_mem_graded hy hx),
      smul_zero]
  · have heq : i = j := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;> simp_all
    subst heq
    have hle : weylSuperGrading R Unit i ≤
        LinearMap.ker
          ((lebedevSupertrace1 R).comp (LinearMap.mulLeft R x) -
            koszulSign i i • (lebedevSupertrace1 R).comp (LinearMap.mulRight R x)) := by
      rw [weylSuperGrading_def, Submodule.span_le]
      rintro _ ⟨⟨α, β⟩, hp, rfl⟩
      change lebedevSupertrace1 R (x * WeylAlgebra.universalPbwBasis R Unit (α, β)) -
        koszulSign i i • lebedevSupertrace1 R (WeylAlgebra.universalPbwBasis R Unit (α, β) * x) = 0
      rw [sub_eq_zero, finsupp_unit_eq_single α, finsupp_unit_eq_single β,
        ← X_pow_mul_D_pow_eq_universalPbwBasis1, ← mul_assoc x,
        lebedevSupertrace1_mul_D_pow, ← mul_assoc (WeylAlgebra.D R () ^ β ()),
        lebedevSupertrace1_mul_X_pow, ← mul_assoc, smul_smul, ← pow_add, add_comm (β ())]
      have hsum : ((Finsupp.single () (α ())).sum fun _ n ↦ n) +
          ((Finsupp.single () (β ())).sum fun _ n ↦ n) = α () + β () := by
        rw [finsupp_sum_single_nat, finsupp_sum_single_nat]
      have hp' : (((α () + β () : ℕ) : ZMod 2)) = i := by
        rw [← hp, pbwParity_apply]
        congr 1
        rw [← hsum]
        congr 1
        · exact (congrArg (fun γ : Unit →₀ ℕ ↦ γ.sum fun _ n ↦ n)
            (finsupp_unit_eq_single α)).symm
        · exact (congrArg (fun γ : Unit →₀ ℕ ↦ γ.sum fun _ n ↦ n)
            (finsupp_unit_eq_single β)).symm
      rcases Nat.even_or_odd (α () + β ()) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hi0 : i = 0 := by
          rw [← hp', hk, ← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        subst hi0
        rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, koszulSign_zero_left, one_smul]
      · have hi1 : i = 1 := by
          rw [← hp', hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            Nat.cast_one]
        subst hi1
        rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, koszulSign_one_one,
          Units.neg_smul, one_smul, neg_one_smul]
    exact sub_eq_zero.mp (hle hy)

/-- Since `lebedevSupertrace1 R 1 = ⅟2 ≠ 0` when `[Nontrivial R]`, the identity `1` does not
belong to the supercommutant `[W_1, W_1]_s` (`main.tex`, line 376). -/
theorem one_notMem_derivedSubmodule_weyl1 (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] :
    (1 : WeylAlgebra R Unit) ∉ LieSuperalgebra.derivedSubmodule (weylSuperGrading R Unit) := by
  intro hmem
  have h0 := (isSupertrace_iff_derivedSubmodule_le (weylSuperGrading R Unit)
    (lebedevSupertrace1 R)).mp (lebedevSupertrace1_isEvenSupertrace R).1 hmem
  rw [LinearMap.mem_ker, lebedevSupertrace1_one] at h0
  exact (isUnit_of_invertible (⅟(2 : R))).ne_zero h0

/-- **Lebedev's heuristic eigenvalue identity** (`main.tex`, "Comment: how to guess the form of
$T$", lines 380–385): every weight-`0` operator `P ∈ weylWeightGrading1 R 0` acts diagonally on
each monomial `x^n` in `MvPolynomial Unit R`, multiplying `x^n` by `(P(x^n))|_{x=1}`. -/
theorem toPolynomialEndAlgHom_X_pow_of_mem_weight_zero {R : Type*} [CommRing R]
    {P : WeylAlgebra R Unit} (hP : P ∈ weylWeightGrading1 R 0) (n : ℕ) :
    let evalOne : MvPolynomial Unit R →ₐ[R] R := MvPolynomial.aeval (fun _ ↦ (1 : R))
    WeylAlgebra.toPolynomialEndAlgHom R Unit P (MvPolynomial.X () ^ n) =
      MvPolynomial.C
          (evalOne (WeylAlgebra.toPolynomialEndAlgHom R Unit P (MvPolynomial.X () ^ n))) *
        MvPolynomial.X () ^ n := by
  intro evalOne
  have hpderivPow : ∀ (a m : ℕ),
      ((MvPolynomial.weylPderiv R () : Module.End R (MvPolynomial Unit R)) ^ a)
          (MvPolynomial.X () ^ m) =
        (Nat.descFactorial m a : R) • MvPolynomial.X () ^ (m - a) := by
    intro a m
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.weylPderiv_pow_monomial,
      Finsupp.single_eq_same, one_mul, ← Finsupp.single_tsub, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  let actAtXn : WeylAlgebra R Unit →ₗ[R] MvPolynomial Unit R :=
    (LinearMap.applyₗ (MvPolynomial.X () ^ n)).comp (toPolynomialEndAlgHom R Unit).toLinearMap
  let scaleXn : R →ₗ[R] MvPolynomial Unit R :=
    (LinearMap.mulRight R (MvPolynomial.X () ^ n)).comp (Algebra.linearMap R (MvPolynomial Unit R))
  let diffMap : WeylAlgebra R Unit →ₗ[R] MvPolynomial Unit R :=
    actAtXn - (scaleXn.comp evalOne.toLinearMap).comp actAtXn
  have hle : weylWeightGrading1 R 0 ≤ LinearMap.ker diffMap := by
    rw [weylWeightGrading1_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, hw, rfl⟩
    have hab : α () = β () := by simp only [pbwWeight1_apply] at hw; omega
    let a := α ()
    rw [finsupp_unit_eq_single α, finsupp_unit_eq_single β, ← hab,
      ← X_pow_mul_D_pow_eq_universalPbwBasis1]
    change WeylAlgebra.toPolynomialEndAlgHom R Unit
        (WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ a) (MvPolynomial.X () ^ n) -
      MvPolynomial.C
          (evalOne (WeylAlgebra.toPolynomialEndAlgHom R Unit
            (WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ a) (MvPolynomial.X () ^ n))) *
        MvPolynomial.X () ^ n = 0
    have hact : WeylAlgebra.toPolynomialEndAlgHom R Unit
        (WeylAlgebra.X R () ^ a * WeylAlgebra.D R () ^ a) (MvPolynomial.X () ^ n) =
        (Nat.descFactorial n a : R) • MvPolynomial.X () ^ n := by
      have hXmul : ∀ (k : ℕ) (f : MvPolynomial Unit R),
          ((WeylAlgebra.toPolynomialEndAlgHom R Unit (WeylAlgebra.X R ()) :
            Module.End R (MvPolynomial Unit R)) ^ k) f = MvPolynomial.X () ^ k * f := by
        intro k f
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp, ihk, WeylAlgebra.toPolynomialEndAlgHom_X,
            MvPolynomial.weylMulX_apply, pow_succ', mul_assoc]
      have hDpow : WeylAlgebra.toPolynomialEndAlgHom R Unit (WeylAlgebra.D R () ^ a) =
          (MvPolynomial.weylPderiv R () : Module.End R (MvPolynomial Unit R)) ^ a := by
        rw [map_pow, WeylAlgebra.toPolynomialEndAlgHom_D]
      rw [map_mul, mul_apply_eq_comp, map_pow, hXmul, hDpow, hpderivPow, mul_smul_comm]
      by_cases hle' : a ≤ n
      · rw [← pow_add, Nat.add_sub_of_le hle']
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hle'), Nat.cast_zero,
          zero_smul, zero_smul]
    rw [hact]
    simp [evalOne, Algebra.smul_def]
  exact sub_eq_zero.mp (hle hP)

end LebedevWeyl1

/-! ### Tensor factorization $W_{\sigma_1 \oplus \sigma_2} \simeq W_{\sigma_1} \otimes W_{\sigma_2}$
and Lebedev's supertrace on $W_n$ (`\label{Le}`, L378) -/

section TensorFactorization

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma algHom_mem_weylSuperGrading {R σ B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (φ : WeylAlgebra R σ →ₐ[R] B)
    (hX : ∀ i : σ, φ (WeylAlgebra.X R i) ∈ ℬ 1)
    (hD : ∀ i : σ, φ (WeylAlgebra.D R i) ∈ ℬ 1)
    {k : ZMod 2} {w : WeylAlgebra R σ} (hw : w ∈ weylSuperGrading R σ k) :
    φ w ∈ ℬ k := by
  have hpow : ∀ {u : B}, u ∈ ℬ 1 → ∀ d : ℕ, u ^ d ∈ ℬ (d : ZMod 2) := by
    intro u hu d
    induction d with
    | zero => simpa using SetLike.one_mem_graded ℬ
    | succ d ih => rw [pow_succ, Nat.cast_add, Nat.cast_one]; exact SetLike.mul_mem_graded ih hu
  have hXmon : ∀ α : σ →₀ ℕ,
      φ (WeylAlgebra.XMonomial R α) ∈ ℬ ((α.sum fun _ n ↦ n : ℕ) : ZMod 2) := by
    classical
    intro α
    induction α using Finsupp.induction with
    | zero => rw [XMonomial_zero, map_one]; simpa using SetLike.one_mem_graded ℬ
    | single_add i d α _ _ ih =>
      rw [XMonomial_add, XMonomial_single, map_mul, map_pow, finsupp_sum_add_nat,
        finsupp_sum_single_nat, Nat.cast_add]
      exact SetLike.mul_mem_graded (hpow (hX i) d) ih
  have hDmon : ∀ β : σ →₀ ℕ,
      φ (WeylAlgebra.DMonomial R β) ∈ ℬ ((β.sum fun _ n ↦ n : ℕ) : ZMod 2) := by
    classical
    intro β
    induction β using Finsupp.induction with
    | zero => rw [DMonomial_zero, map_one]; simpa using SetLike.one_mem_graded ℬ
    | single_add i d β _ _ ih =>
      rw [DMonomial_add, DMonomial_single, map_mul, map_pow, finsupp_sum_add_nat,
        finsupp_sum_single_nat, Nat.cast_add]
      exact SetLike.mul_mem_graded (hpow (hD i) d) ih
  have hle : weylSuperGrading R σ k ≤ (ℬ k).comap φ.toLinearMap := by
    rw [weylSuperGrading_def, Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl, rfl⟩
    change φ (WeylAlgebra.universalPbwBasis R σ (α, β)) ∈ ℬ (pbwParity (α, β))
    rw [universalPbwBasis_apply, map_mul, pbwParity_apply, Nat.cast_add]
    exact SetLike.mul_mem_graded (hXmon α) (hDmon β)
  exact hle hw

private lemma isEvenSupertrace_comp_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ (k : ZMod 2) (x : A), x ∈ 𝒜 k → e x ∈ ℬ k)
    {T : B →ₗ[R] R} (hT : IsEvenSupertrace ℬ T) :
    IsEvenSupertrace 𝒜 (T.comp e.toLinearMap) := by
  refine ⟨?_, fun x hx ↦ hT.2 (e x) (he 1 x hx)⟩
  rw [isSupertrace_ofGradedAlgebra_iff 𝒜]
  intro i j x hx y hy
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
  exact (isSupertrace_ofGradedAlgebra_iff ℬ).mp hT.1 i j (e x) (he i x hx) (e y) (he j y hy)

/-- Functorial `R`-algebra map `WeylAlgebra R σ₁ →ₐ[R] WeylAlgebra R σ₂` along an injective map
`f : σ₁ → σ₂`. -/
noncomputable def weylMapInj (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (f : σ₁ → σ₂)
    (hf : Function.Injective f) : WeylAlgebra R σ₁ →ₐ[R] WeylAlgebra R σ₂ :=
  WeylAlgebra.lift R ⟨(fun i ↦ WeylAlgebra.X R (f i), fun i ↦ WeylAlgebra.D R (f i)),
    ⟨fun i j ↦ WeylAlgebra.X_mul_X (f i) (f j),
     fun i j ↦ WeylAlgebra.D_mul_D (f i) (f j),
     fun _ _ hij ↦ WeylAlgebra.D_mul_X_of_ne (hf.ne hij),
     fun i ↦ WeylAlgebra.D_mul_X_self (f i)⟩⟩

@[simp] theorem weylMapInj_X (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (f : σ₁ → σ₂)
    (hf : Function.Injective f) (i : σ₁) :
    weylMapInj R f hf (WeylAlgebra.X R i) = WeylAlgebra.X R (f i) :=
  WeylAlgebra.lift_X _ i

@[simp] theorem weylMapInj_D (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (f : σ₁ → σ₂)
    (hf : Function.Injective f) (i : σ₁) :
    weylMapInj R f hf (WeylAlgebra.D R i) = WeylAlgebra.D R (f i) :=
  WeylAlgebra.lift_D _ i

/-- Index bijection `e : σ₁ ≃ σ₂` induces an `R`-algebra isomorphism
`WeylAlgebra R σ₁ ≃ₐ[R] WeylAlgebra R σ₂`. -/
noncomputable def weylCongrAlgEquiv (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) :
    WeylAlgebra R σ₁ ≃ₐ[R] WeylAlgebra R σ₂ :=
  AlgEquiv.ofAlgHom (weylMapInj R e e.injective) (weylMapInj R e.symm e.symm.injective)
    (WeylAlgebra.algHom_ext (fun i ↦ by simp) (fun i ↦ by simp))
    (WeylAlgebra.algHom_ext (fun i ↦ by simp) (fun i ↦ by simp))

@[simp] theorem weylCongrAlgEquiv_X (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂)
    (i : σ₁) : weylCongrAlgEquiv R e (WeylAlgebra.X R i) = WeylAlgebra.X R (e i) :=
  weylMapInj_X R e e.injective i

@[simp] theorem weylCongrAlgEquiv_D (R : Type*) [CommSemiring R] {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂)
    (i : σ₁) : weylCongrAlgEquiv R e (WeylAlgebra.D R i) = WeylAlgebra.D R (e i) :=
  weylMapInj_D R e e.injective i

theorem weylCongrAlgEquiv_mem_weylSuperGrading {R σ₁ σ₂ : Type*} [CommRing R] (e : σ₁ ≃ σ₂)
    {k : ZMod 2} {w : WeylAlgebra R σ₁} (hw : w ∈ weylSuperGrading R σ₁ k) :
    weylCongrAlgEquiv R e w ∈ weylSuperGrading R σ₂ k :=
  algHom_mem_weylSuperGrading (weylSuperGrading R σ₂) (weylCongrAlgEquiv R e).toAlgHom
    (fun i ↦ by simpa using X_mem_weylSuperGrading_one (e i))
    (fun i ↦ by simpa using D_mem_weylSuperGrading_one (e i)) hw

private noncomputable def weylSumFwd (R σ₁ σ₂ : Type*) [CommRing R] :
    WeylAlgebra R (σ₁ ⊕ σ₂) →ₐ[R] (WeylAlgebra R σ₁ ⊗[R] WeylAlgebra R σ₂) :=
  WeylAlgebra.lift R
    ⟨(Sum.elim (fun i ↦ WeylAlgebra.X R i ⊗ₜ[R] (1 : WeylAlgebra R σ₂))
        (fun j ↦ (1 : WeylAlgebra R σ₁) ⊗ₜ[R] WeylAlgebra.X R j),
      Sum.elim (fun i ↦ WeylAlgebra.D R i ⊗ₜ[R] (1 : WeylAlgebra R σ₂))
        (fun j ↦ (1 : WeylAlgebra R σ₁) ⊗ₜ[R] WeylAlgebra.D R j)),
     ⟨fun a b ↦ by
        rcases a with i | i <;> rcases b with j | j <;>
          simp [Algebra.TensorProduct.tmul_mul_tmul, WeylAlgebra.X_mul_X],
      fun a b ↦ by
        rcases a with i | i <;> rcases b with j | j <;>
          simp [Algebra.TensorProduct.tmul_mul_tmul, WeylAlgebra.D_mul_D],
      fun a b hab ↦ by
        rcases a with i | i <;> rcases b with j | j
        · simp [Algebra.TensorProduct.tmul_mul_tmul,
            WeylAlgebra.D_mul_X_of_ne (fun h ↦ hab (congrArg Sum.inl h))]
        · simp [Algebra.TensorProduct.tmul_mul_tmul]
        · simp [Algebra.TensorProduct.tmul_mul_tmul]
        · simp [Algebra.TensorProduct.tmul_mul_tmul,
            WeylAlgebra.D_mul_X_of_ne (fun h ↦ hab (congrArg Sum.inr h))],
      fun a ↦ by
        rcases a with i | j
        · simp [Algebra.TensorProduct.tmul_mul_tmul, WeylAlgebra.D_mul_X_self,
            TensorProduct.add_tmul]; rfl
        · simp [Algebra.TensorProduct.tmul_mul_tmul, WeylAlgebra.D_mul_X_self,
            TensorProduct.tmul_add]; rfl⟩⟩

/-- Canonical `R`-algebra isomorphism
`WeylAlgebra R (σ₁ ⊕ σ₂) ≃ₐ[R] WeylAlgebra R σ₁ ⊗[R] WeylAlgebra R σ₂`. -/
noncomputable def weylSumAlgEquiv (R σ₁ σ₂ : Type*) [CommRing R] :
    WeylAlgebra R (σ₁ ⊕ σ₂) ≃ₐ[R] (WeylAlgebra R σ₁ ⊗[R] WeylAlgebra R σ₂) :=
  let inlHom := weylMapInj R (Sum.inl : σ₁ → σ₁ ⊕ σ₂) Sum.inl_injective
  let inrHom := weylMapInj R (Sum.inr : σ₂ → σ₁ ⊕ σ₂) Sum.inr_injective
  let bwd : (WeylAlgebra R σ₁ ⊗[R] WeylAlgebra R σ₂) →ₐ[R] WeylAlgebra R (σ₁ ⊕ σ₂) :=
    Algebra.TensorProduct.lift inlHom inrHom fun u v ↦ by
      induction u using WeylAlgebra.induction_on with
      | halg r => rw [AlgHom.commutes]; exact Algebra.commutes r _
      | hadd a b ha hb => rw [map_add]; exact ha.add_left hb
      | hmul a b ha hb => rw [map_mul]; exact ha.mul_left hb
      | hX i =>
        rw [weylMapInj_X]
        induction v using WeylAlgebra.induction_on with
        | halg s => rw [AlgHom.commutes]; exact (Algebra.commutes s _).symm
        | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
        | hmul a b ha hb => rw [map_mul]; exact ha.mul_right hb
        | hX j => rw [weylMapInj_X]; exact WeylAlgebra.commute_X _ _
        | hD j => rw [weylMapInj_D]; exact (WeylAlgebra.commute_D_X_of_ne Sum.inr_ne_inl).symm
      | hD i =>
        rw [weylMapInj_D]
        induction v using WeylAlgebra.induction_on with
        | halg s => rw [AlgHom.commutes]; exact (Algebra.commutes s _).symm
        | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
        | hmul a b ha hb => rw [map_mul]; exact ha.mul_right hb
        | hX j => rw [weylMapInj_X]; exact WeylAlgebra.commute_D_X_of_ne Sum.inl_ne_inr
        | hD j => rw [weylMapInj_D]; exact WeylAlgebra.commute_D _ _
  AlgEquiv.ofAlgHom (weylSumFwd R σ₁ σ₂) bwd
    (Algebra.TensorProduct.ext
      (WeylAlgebra.algHom_ext (fun i ↦ by simp [weylSumFwd, bwd, inlHom])
        (fun i ↦ by simp [weylSumFwd, bwd, inlHom]))
      (WeylAlgebra.algHom_ext (fun j ↦ by simp [weylSumFwd, bwd, inrHom])
        (fun j ↦ by simp [weylSumFwd, bwd, inrHom])))
    (WeylAlgebra.algHom_ext
      (fun s ↦ by rcases s with i | j <;> simp [weylSumFwd, bwd, inlHom, inrHom])
      (fun s ↦ by rcases s with i | j <;> simp [weylSumFwd, bwd, inlHom, inrHom]))

@[simp] theorem weylSumAlgEquiv_X_inl (R σ₁ σ₂ : Type*) [CommRing R] (i : σ₁) :
    weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.X R (Sum.inl i)) =
      WeylAlgebra.X R i ⊗ₜ[R] (1 : WeylAlgebra R σ₂) :=
  WeylAlgebra.lift_X _ (Sum.inl i)

@[simp] theorem weylSumAlgEquiv_X_inr (R σ₁ σ₂ : Type*) [CommRing R] (j : σ₂) :
    weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.X R (Sum.inr j)) =
      (1 : WeylAlgebra R σ₁) ⊗ₜ[R] WeylAlgebra.X R j :=
  WeylAlgebra.lift_X _ (Sum.inr j)

@[simp] theorem weylSumAlgEquiv_D_inl (R σ₁ σ₂ : Type*) [CommRing R] (i : σ₁) :
    weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.D R (Sum.inl i)) =
      WeylAlgebra.D R i ⊗ₜ[R] (1 : WeylAlgebra R σ₂) :=
  WeylAlgebra.lift_D _ (Sum.inl i)

@[simp] theorem weylSumAlgEquiv_D_inr (R σ₁ σ₂ : Type*) [CommRing R] (j : σ₂) :
    weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.D R (Sum.inr j)) =
      (1 : WeylAlgebra R σ₁) ⊗ₜ[R] WeylAlgebra.D R j :=
  WeylAlgebra.lift_D _ (Sum.inr j)

theorem weylSumAlgEquiv_mem_tensorTotalGrading {R σ₁ σ₂ : Type*} [CommRing R] {k : ZMod 2}
    {w : WeylAlgebra R (σ₁ ⊕ σ₂)} (hw : w ∈ weylSuperGrading R (σ₁ ⊕ σ₂) k) :
    weylSumAlgEquiv R σ₁ σ₂ w ∈
      tensorTotalGrading (weylSuperGrading R σ₁) (weylSuperGrading R σ₂) k := by
  refine algHom_mem_weylSuperGrading
    (tensorTotalGrading (weylSuperGrading R σ₁) (weylSuperGrading R σ₂))
    (weylSumAlgEquiv R σ₁ σ₂).toAlgHom (fun s ↦ ?_) (fun s ↦ ?_) hw
  · rcases s with i | j
    · change weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.X R (Sum.inl i)) ∈ _
      rw [weylSumAlgEquiv_X_inl]
      exact tmul_mem_tensorTotalGrading _ _ (X_mem_weylSuperGrading_one i)
        (SetLike.one_mem_graded _) (by decide)
    · change weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.X R (Sum.inr j)) ∈ _
      rw [weylSumAlgEquiv_X_inr]
      exact tmul_mem_tensorTotalGrading _ _ (SetLike.one_mem_graded _)
        (X_mem_weylSuperGrading_one j) (by decide)
  · rcases s with i | j
    · change weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.D R (Sum.inl i)) ∈ _
      rw [weylSumAlgEquiv_D_inl]
      exact tmul_mem_tensorTotalGrading _ _ (D_mem_weylSuperGrading_one i)
        (SetLike.one_mem_graded _) (by decide)
    · change weylSumAlgEquiv R σ₁ σ₂ (WeylAlgebra.D R (Sum.inr j)) ∈ _
      rw [weylSumAlgEquiv_D_inr]
      exact tmul_mem_tensorTotalGrading _ _ (SetLike.one_mem_graded _)
        (D_mem_weylSuperGrading_one j) (by decide)

/-- Canonical index decomposition `Fin (n + 1) ≃ Fin n ⊕ Unit`. -/
def finSuccEquivSumUnit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
  (finSuccEquivLast (n := n)).trans (Equiv.optionEquivSumPUnit (Fin n))

/-- **Lebedev's supertrace on $W_n$** (`WeylAlgebra R (Fin n)`), constructed inductively via
`W_{n+1} ≃ₐ[R] W_n ⊗[R] W_1` and General Fact 2 (`untwistedTraceTensor`, `main.tex` line 378). -/
noncomputable def lebedevSupertraceFin (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (n : ℕ) → WeylAlgebra R (Fin n) →ₗ[R] R
  | 0 => (WeylAlgebra.isEmptyAlgEquiv R (Fin 0)).symm.toLinearMap
  | n + 1 =>
      (untwistedTraceTensor (lebedevSupertraceFin R n) (lebedevSupertrace1 R)).comp
        (((weylCongrAlgEquiv R (finSuccEquivSumUnit n)).trans
          (weylSumAlgEquiv R (Fin n) Unit)).toLinearMap)

theorem lebedevSupertraceFin_zero_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (w : WeylAlgebra R (Fin 0)) :
    lebedevSupertraceFin R 0 w = (WeylAlgebra.isEmptyAlgEquiv R (Fin 0)).symm w := by
  rfl

theorem lebedevSupertraceFin_succ_apply (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (w : WeylAlgebra R (Fin (n + 1))) :
    lebedevSupertraceFin R (n + 1) w =
      untwistedTraceTensor (lebedevSupertraceFin R n) (lebedevSupertrace1 R)
        (weylSumAlgEquiv R (Fin n) Unit (weylCongrAlgEquiv R (finSuccEquivSumUnit n) w)) := by
  rfl

/-- On `1 : WeylAlgebra R (Fin n)`, `lebedevSupertraceFin R n 1 = (⅟(2 : R)) ^ n`. -/
@[simp] theorem lebedevSupertraceFin_one (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    lebedevSupertraceFin R n 1 = (⅟(2 : R)) ^ n := by
  induction n with
  | zero => simp [lebedevSupertraceFin_zero_apply]
  | succ n ih =>
    rw [lebedevSupertraceFin_succ_apply, map_one, map_one, untwistedTraceTensor_one, ih,
      lebedevSupertrace1_one, pow_succ]

/-- **Lemma 5.2 (`\label{Le}`, lines 335–378)**: for every `n : ℕ`, `lebedevSupertraceFin R n` is
an even supertrace on `(WeylAlgebra R (Fin n), weylSuperGrading R (Fin n))`. -/
theorem lebedevSupertraceFin_isEvenSupertrace (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) :
    IsEvenSupertrace (weylSuperGrading R (Fin n)) (lebedevSupertraceFin R n) := by
  induction n with
  | zero =>
    have hcomm : ∀ x y : WeylAlgebra R (Fin 0), x * y = y * x := by
      intro x y
      apply (WeylAlgebra.isEmptyAlgEquiv R (Fin 0)).symm.injective
      simp [mul_comm]
    have hodd0 : weylSuperGrading R (Fin 0) 1 = ⊥ := by
      rw [weylSuperGrading_def, Submodule.span_eq_bot]
      rintro _ ⟨⟨α, β⟩, hp, rfl⟩
      have hα : α = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      have hβ : β = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      subst hα hβ
      exact absurd hp (by decide)
    refine ⟨?_, fun x hx ↦ by rw [hodd0, Submodule.mem_bot] at hx; simp [hx]⟩
    rw [isSupertrace_ofGradedAlgebra_iff (weylSuperGrading R (Fin 0))]
    intro i j x hx y _
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [koszulSign_zero_left, one_smul, hcomm x y]
    · rw [hodd0, Submodule.mem_bot] at hx; simp [hx]
  | succ n ih =>
    have hsub : lebedevSupertraceFin R (n + 1) =
        (untwistedTraceTensor (lebedevSupertraceFin R n) (lebedevSupertrace1 R)).comp
          (((weylCongrAlgEquiv R (finSuccEquivSumUnit n)).trans
            (weylSumAlgEquiv R (Fin n) Unit)).toLinearMap) := by
      ext w; exact lebedevSupertraceFin_succ_apply R n w
    rw [hsub]
    exact isEvenSupertrace_comp_algEquiv (weylSuperGrading R (Fin (n + 1)))
      (tensorTotalGrading (weylSuperGrading R (Fin n)) (weylSuperGrading R Unit))
      ((weylCongrAlgEquiv R (finSuccEquivSumUnit n)).trans (weylSumAlgEquiv R (Fin n) Unit))
      (fun k w hw ↦ weylSumAlgEquiv_mem_tensorTotalGrading
        (weylCongrAlgEquiv_mem_weylSuperGrading (finSuccEquivSumUnit n) hw))
      (isEvenSupertrace_untwistedTensor _ _ ih (lebedevSupertrace1_isEvenSupertrace R))

/-- Over any nontrivial commutative ring with `2` invertible, `lebedevSupertraceFin R n ≠ 0`. -/
theorem lebedevSupertraceFin_ne_zero (R : Type*) [CommRing R] [Invertible (2 : R)] [Nontrivial R]
    (n : ℕ) : lebedevSupertraceFin R n ≠ 0 := by
  intro h0
  have h1 : lebedevSupertraceFin R n 1 = 0 := by rw [h0]; rfl
  rw [lebedevSupertraceFin_one] at h1
  exact ((isUnit_of_invertible (⅟(2 : R))).pow n).ne_zero h1

end TensorFactorization

end

end Papers.arxiv_2302_11857
