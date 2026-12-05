module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Tactic.Positivity

/-!
# Diagonal Jordan Algebras, Polyhedral LISC Cones, and the Schur Cone

This module formalizes the nonnegative orthant, simplex spectraplex projection, general positively
linearly independent polyhedral cones, and the Schur cone from Sections 3 and 6.1 of Welington de
Oliveira, Valentina Sessa, and David Sossa, *"Computing critical angles between two convex cones"*
(`arXiv:2310.00081v1`), in Lean with standard Lean axioms:

1. **Uniqueness of Hilbert-space projection onto convex sets**: `unique_isMinOn_hilbert`.
2. **Diagonal Jordan algebra `CommJordan.DiagJordan n` (`ℝ^n_+`)**: `1`-scalarizability,
   primitive idempotent classification, LISC representation of `ProperCone.nonnegOrthant (Fin n)`,
   and water-filling spectraplex projection via `Optimization.projSimplex` (Examples 1(a) and 3(a)).
3. **Polyhedral cones (`ProperCone.fgSpan`)**: positive linear independence `IsPosLinIndep`,
   equivalence with non-vanishing generators and salience, and LISC representation (Example 2(a)).
4. **Schur cone (`schurCone n`)**: definition by nonnegative prefix sums and zero total sum,
   generator map `schurMap`, equality `schurCone n = ProperCone.fgSpan (schurGen n)`,
   LISC representation, and nontriviality for `n ≥ 2` (Section 6.1).

## Main declarations

- `Papers.arxiv_2310_00081.unique_isMinOn_hilbert`,
  `Papers.arxiv_2310_00081.isScalarizable_one_diagJordan`,
  `Papers.arxiv_2310_00081.isLiscRep_nonnegOrthant`,
  `Papers.arxiv_2310_00081.isLiscCone_nonnegOrthant`,
  `Papers.arxiv_2310_00081.projSpectraplexDiag`,
  `Papers.arxiv_2310_00081.exists_projSpectraplexDiag_eq_max`,
  `Papers.arxiv_2310_00081.IsPosLinIndep`,
  `Papers.arxiv_2310_00081.polyhedralMap`,
  `Papers.arxiv_2310_00081.isLiscRep_polyhedral`,
  `Papers.arxiv_2310_00081.schurCone`,
  `Papers.arxiv_2310_00081.schurGen`,
  `Papers.arxiv_2310_00081.schurMap`,
  `Papers.arxiv_2310_00081.schurCone_eq_fgSpan`,
  `Papers.arxiv_2310_00081.isLiscRep_schurCone`.

## Source correspondence

`main.tex`:
- Section 3, Example 1(a), Example 2(a), Example 3(a):
  `isScalarizable_one_diagJordan`, `isLiscRep_nonnegOrthant`, `projSpectraplexDiag`,
  `exists_projSpectraplexDiag_eq_max`, `IsPosLinIndep`, `polyhedralMap`, `isLiscRep_polyhedral`.
- Section 6.1 (`Critical angles between two polyhedral cones`, lines 1061–1095):
  `schurCone`, `schurGen`, `schurMap`, `schurCone_eq_fgSpan`, `isLiscRep_schurCone`,
  `isNontrivialCone_schurCone`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2310_00081

/-- Uniqueness of the nearest-point minimizer of `z ↦ (1 / 2) * ‖z - b‖ ^ 2` on a convex set `S`
in a real inner product space. -/
theorem unique_isMinOn_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {b p q : E} (hp : p ∈ S) (hq : q ∈ S)
    (hp_min : IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2) S p)
    (hq_min : IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2) S q) : p = q := by
  let mid : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have h1 : ‖p - b‖ ^ 2 ≤ ‖q - b‖ ^ 2 := by
    have h : (1 / 2 : ℝ) * ‖p - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q - b‖ ^ 2 := hp_min hq
    linarith
  have hmid_mem : mid ∈ S := hS hp hq (by norm_num) (by norm_num) (by norm_num)
  have h2 : ‖q - b‖ ^ 2 ≤ ‖mid - b‖ ^ 2 := by
    have h : (1 / 2 : ℝ) * ‖q - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖mid - b‖ ^ 2 := hq_min hmid_mem
    linarith
  have hpara := parallelogram_law_with_norm ℝ (p - b) (q - b)
  have hmid_eq : mid - b = (1 / 2 : ℝ) • ((p - b) + (q - b)) := by dsimp [mid]; module
  have hmid_norm : ‖mid - b‖ ^ 2 = (1 / 4 : ℝ) * ‖(p - b) + (q - b)‖ ^ 2 := by
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  rw [show (p - b) - (q - b) = p - q by abel] at hpara
  have hzero : ‖p - q‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - q)]))

/-! ### 1. Nonnegative Orthant `ℝ^n_+` via `CommJordan.DiagJordan n` -/

section DiagJordanCones

/-- `CommJordan.DiagJordan n` is scalarizable with scaling factor `κ = 1`. -/
theorem isScalarizable_one_diagJordan (n : ℕ) : IsScalarizable 1 (CommJordan.DiagJordan n) :=
  isScalarizable_one_of_isCanonicalTraceInner (CommJordan.DiagJordan n)

/-- Membership in `symmetricCone (CommJordan.DiagJordan n)` means coordinatewise nonnegativity. -/
theorem mem_symmetricCone_diagJordan_iff {n : ℕ} {x : CommJordan.DiagJordan n} :
    x ∈ symmetricCone (CommJordan.DiagJordan n) ↔ ∀ i : Fin n, 0 ≤ x.toLp i := by
  rw [mem_symmetricCone_iff_exists_sq]
  refine ⟨fun ⟨y, hy⟩ i ↦ by rw [← hy]; exact mul_self_nonneg _, fun hx ↦
    ⟨⟨WithLp.toLp 2 fun i ↦ Real.sqrt (x.toLp.ofLp i)⟩,
      CommJordan.DiagJordan.ext (by ext i; exact Real.mul_self_sqrt (hx i))⟩⟩

/-- `CommJordan.DiagJordan.toLpLinearIsometryEquiv n` maps `symmetricCone (DiagJordan n)` onto
`ProperCone.nonnegOrthant (Fin n)`. -/
theorem symmetricCone_diagJordan_image (n : ℕ) :
    (CommJordan.DiagJordan.toLpLinearIsometryEquiv n).toLinearMap ''
        (symmetricCone (CommJordan.DiagJordan n) : Set (CommJordan.DiagJordan n)) =
      (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_diagJordan_iff,
    ProperCone.mem_nonnegOrthant_iff]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v⟩, hv, rfl⟩⟩

/-- Every primitive idempotent of `CommJordan.DiagJordan n` is `basisIdem i`. -/
theorem isPrimitiveIdempotent_diagJordan_iff {n : ℕ} {c : CommJordan.DiagJordan n} :
    CommJordan.IsPrimitiveIdempotent c ↔ ∃ i : Fin n, c = CommJordan.DiagJordan.basisIdem i := by
  refine ⟨fun hc ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ CommJordan.DiagJordan.isPrimitiveIdempotent_basisIdem i⟩
  have hcoord : ∀ j : Fin n, c.toLp.ofLp j = 0 ∨ c.toLp.ofLp j = 1 := fun j ↦ by
    have hj := congrArg (fun x : CommJordan.DiagJordan n ↦ x.toLp.ofLp j) hc.1.eq
    simp only [CommJordan.DiagJordan.mul_toLp_apply] at hj
    rcases mul_eq_zero.mp (show c.toLp.ofLp j * (c.toLp.ofLp j - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hex : ∃ i : Fin n, c.toLp.ofLp i = 1 := by
    by_contra! hall
    exact hc.2.1 <| CommJordan.DiagJordan.ext (by ext j; exact (hcoord j).resolve_right (hall j))
  obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩
  let rem : CommJordan.DiagJordan n := c - CommJordan.DiagJordan.basisIdem i
  have hrem : ∀ j : Fin n, rem.toLp.ofLp j = if j = i then 0 else c.toLp.ofLp j := fun j ↦ by
    simp only [rem, CommJordan.DiagJordan.sub_toLp, PiLp.sub_apply,
      CommJordan.DiagJordan.basisIdem_apply]
    split_ifs with h
    · subst h; simp [hi]
    · simp
  have hrem_idem : IsIdempotentElem rem := CommJordan.DiagJordan.ext <| by
    ext j; simp only [CommJordan.DiagJordan.mul_toLp_apply, hrem]
    split_ifs
    · ring
    · rcases hcoord j with h0 | h1
      · simp [h0]
      · simp [h1]
  have horth : CommJordan.DiagJordan.basisIdem i * rem = 0 := CommJordan.DiagJordan.ext <| by
    ext j; simp only [CommJordan.DiagJordan.mul_toLp_apply, CommJordan.DiagJordan.basisIdem_apply,
      hrem, CommJordan.DiagJordan.zero_toLp, PiLp.zero_apply]
    split_ifs <;> ring
  rcases hc.2.2 (CommJordan.DiagJordan.basisIdem i) rem
      (CommJordan.DiagJordan.isPrimitiveIdempotent_basisIdem i).1 hrem_idem horth
      (add_sub_cancel _ _) with h0 | h0
  · exact absurd h0 (CommJordan.DiagJordan.isPrimitiveIdempotent_basisIdem i).2.1
  · have hadd := add_sub_cancel (CommJordan.DiagJordan.basisIdem i) c
    change CommJordan.DiagJordan.basisIdem i + rem = c at hadd
    rw [h0, add_zero] at hadd; exact hadd.symm

/-- `ProperCone.nonnegOrthant (Fin n)` admits a canonical LISC representation on `DiagJordan n`.
-/
theorem isLiscRep_nonnegOrthant (n : ℕ) :
    IsLiscRep (CommJordan.DiagJordan.toLpLinearIsometryEquiv n).toLinearMap
      (ProperCone.nonnegOrthant (Fin n)) :=
  ⟨symmetricCone_diagJordan_image n,
    fun _ hc h0 ↦ hc.ne_zero ((CommJordan.DiagJordan.toLpLinearIsometryEquiv n).injective h0),
    (ProperCone.isRegular_nonnegOrthant (Fin n)).isSalient⟩

/-- `ProperCone.nonnegOrthant (Fin n)` is a LISC cone for every `n : ℕ`. -/
theorem isLiscCone_nonnegOrthant (n : ℕ) : IsLiscCone (ProperCone.nonnegOrthant (Fin n)) :=
  (isLiscRep_nonnegOrthant n).isLiscCone

/-- For `n > 0`, `ProperCone.nonnegOrthant (Fin n)` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_nonnegOrthant {n : ℕ} (hn : 0 < n) :
    IsNontrivialCone (ProperCone.nonnegOrthant (Fin n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈ ProperCone.nonnegOrthant (Fin n) := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [hi]
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hmem; simp at h0
  · have hmem : (-EuclideanSpace.single i₀ (1 : ℝ)) ∈
        (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) := trivial
    rw [← htop, ProperCone.mem_nonnegOrthant_iff] at hmem
    have h0 := hmem i₀; simp at h0; linarith

/-- The spectraplex of `CommJordan.DiagJordan n` identifies with `Optimization.stdSimplex (Fin n)`.
-/
theorem mem_spectraplex_diagJordan_iff {n : ℕ} {x : CommJordan.DiagJordan n} :
    x ∈ spectraplex (CommJordan.DiagJordan n) ↔ x.toLp ∈ Optimization.stdSimplex (Fin n) := by
  rw [mem_spectraplex_iff, mem_symmetricCone_diagJordan_iff, Optimization.mem_stdSimplex_iff]
  refine and_congr_right fun _ ↦ ?_
  have h1 : ⟪(1 : CommJordan.DiagJordan n), x⟫_ℝ = ∑ i : Fin n, x.toLp i := by
    change ⟪(1 : CommJordan.DiagJordan n).toLp, x.toLp⟫_ℝ = ∑ i : Fin n, x.toLp i
    simp [PiLp.inner_apply]
  rw [h1]

/-- Orthogonal projection of `b : CommJordan.DiagJordan n` onto `spectraplex (DiagJordan n)`. -/
noncomputable def projSpectraplexDiag {n : ℕ} (b : CommJordan.DiagJordan n) :
    CommJordan.DiagJordan n := ⟨Optimization.projSimplex b.toLp⟩

/-- Definitional unfolding of `projSpectraplexDiag`. -/
theorem projSpectraplexDiag_def {n : ℕ} (b : CommJordan.DiagJordan n) :
    projSpectraplexDiag b = ⟨Optimization.projSimplex b.toLp⟩ := rfl

/-- Coordinate projection formula `(projSpectraplexDiag b).toLp = Optimization.projSimplex b.toLp`.
-/
@[simp]
theorem projSpectraplexDiag_toLp {n : ℕ} (b : CommJordan.DiagJordan n) :
    (projSpectraplexDiag b).toLp = Optimization.projSimplex b.toLp := rfl

/-- `projSpectraplexDiag b` lies in `spectraplex (CommJordan.DiagJordan n)` whenever `n ≠ 0`. -/
theorem projSpectraplexDiag_mem {n : ℕ} [NeZero n] (b : CommJordan.DiagJordan n) :
    projSpectraplexDiag b ∈ spectraplex (CommJordan.DiagJordan n) :=
  mem_spectraplex_diagJordan_iff.mpr (Optimization.projSimplex_mem b.toLp)

/-- `projSpectraplexDiag b` solves the spectraplex projection problem on `DiagJordan n`. -/
theorem isMinOn_projSpectraplexDiag {n : ℕ} [NeZero n] (b : CommJordan.DiagJordan n) :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2)
      (spectraplex (CommJordan.DiagJordan n)) (projSpectraplexDiag b) := by
  intro x hx
  have hvi :=
    Optimization.inner_sub_projSimplex_nonpos b.toLp (mem_spectraplex_diagJordan_iff.mp hx)
  change ⟪b.toLp - (projSpectraplexDiag b).toLp,
    x.toLp - (projSpectraplexDiag b).toLp⟫_ℝ ≤ 0 at hvi
  change (1 / 2 : ℝ) * ‖(projSpectraplexDiag b).toLp - b.toLp‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖x.toLp - b.toLp‖ ^ 2
  have hdiff : x.toLp - b.toLp =
      (x.toLp - (projSpectraplexDiag b).toLp) - (b.toLp - (projSpectraplexDiag b).toLp) := by abel
  have hsq : ‖x.toLp - b.toLp‖ ^ 2 = ‖x.toLp - (projSpectraplexDiag b).toLp‖ ^ 2 +
      ‖(projSpectraplexDiag b).toLp - b.toLp‖ ^ 2 -
      2 * ⟪b.toLp - (projSpectraplexDiag b).toLp, x.toLp - (projSpectraplexDiag b).toLp⟫_ℝ := by
    rw [hdiff, norm_sub_sq_real, norm_sub_rev b.toLp (projSpectraplexDiag b).toLp, real_inner_comm]
    ring
  rw [hsq]; nlinarith [sq_nonneg ‖x.toLp - (projSpectraplexDiag b).toLp‖]

/-- Uniqueness characterization of `projSpectraplexDiag b` on `spectraplex (DiagJordan n)`. -/
theorem eq_projSpectraplexDiag_iff {n : ℕ} [NeZero n] {b x : CommJordan.DiagJordan n} :
    (x ∈ spectraplex (CommJordan.DiagJordan n) ∧
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2)
        (spectraplex (CommJordan.DiagJordan n)) x) ↔ x = projSpectraplexDiag b :=
  ⟨fun ⟨hx_mem, hx_min⟩ ↦ unique_isMinOn_hilbert convex_spectraplex hx_mem
      (projSpectraplexDiag_mem b) hx_min (isMinOn_projSpectraplexDiag b),
    fun h ↦ h ▸ ⟨projSpectraplexDiag_mem b, isMinOn_projSpectraplexDiag b⟩⟩

/-- Water-filling characterization of `projSpectraplexDiag`. -/
theorem exists_projSpectraplexDiag_eq_max {n : ℕ} [NeZero n] (b : CommJordan.DiagJordan n) :
    ∃ μ : ℝ, (∀ i : Fin n, (projSpectraplexDiag b).toLp i = max 0 (b.toLp i + μ)) ∧
      ∑ i : Fin n, max 0 (b.toLp i + μ) = 1 := by
  obtain ⟨lam, hmax, hsum⟩ := Optimization.exists_projSimplex_eq_max b.toLp
  refine ⟨-lam, fun i ↦ by simpa [projSpectraplexDiag, sub_eq_add_neg] using hmax i, ?_⟩
  calc ∑ i : Fin n, max 0 (b.toLp i + -lam)
      = ∑ i : Fin n, Optimization.projSimplex b.toLp i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← sub_eq_add_neg, ← hmax i]
    _ = 1 := hsum

/-- Converse water-filling characterization of `projSpectraplexDiag`. -/
theorem eq_projSpectraplexDiag_of_eq_max {n : ℕ} [NeZero n] {b x : CommJordan.DiagJordan n}
    {μ : ℝ} (hx : ∀ i : Fin n, x.toLp i = max 0 (b.toLp i + μ))
    (hsum : ∑ i : Fin n, x.toLp i = 1) : x = projSpectraplexDiag b :=
  CommJordan.DiagJordan.ext <| Optimization.eq_projSimplex_of_eq_max (lam := -μ)
    (fun i ↦ by simpa [sub_neg_eq_add] using hx i) hsum

end DiagJordanCones

/-! ### 2. Polyhedral Cones (`ProperCone.fgSpan`) -/

section PolyhedralCones

/-- Positive linear independence of `g : ι → E`: any nonnegative linear combination equal to `0`
has all zero coefficients. -/
def IsPosLinIndep {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (g : ι → E) : Prop :=
  ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i • g i = 0 → ∀ i, α i = 0

/-- Definitional unfolding of `IsPosLinIndep`. -/
theorem isPosLinIndep_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (g : ι → E) :
    IsPosLinIndep g = (∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i • g i = 0 → ∀ i, α i = 0) := rfl

/-- Characterization of `IsPosLinIndep`. -/
@[simp, grind =]
theorem isPosLinIndep_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    {g : ι → E} :
    IsPosLinIndep g ↔ ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i • g i = 0 → ∀ i, α i = 0 := .rfl

/-- Generator matrix map `x ↦ ∑ i, x.toLp i • g i` from `CommJordan.DiagJordan p` into `E`. -/
noncomputable def polyhedralMap {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    (g : Fin p → E) : CommJordan.DiagJordan p →ₗ[ℝ] E where
  toFun x := ∑ i, x.toLp i • g i
  map_add' x y := by simp only [CommJordan.DiagJordan.add_toLp, PiLp.add_apply, add_smul,
    Finset.sum_add_distrib]
  map_smul' r x := by simp only [CommJordan.DiagJordan.smul_toLp, PiLp.smul_apply, smul_eq_mul,
    RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional unfolding of `polyhedralMap`. -/
theorem polyhedralMap_def {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    (g : Fin p → E) : polyhedralMap g =
      { toFun := fun x ↦ ∑ i, x.toLp i • g i
        map_add' := fun x y ↦ by
          simp only [CommJordan.DiagJordan.add_toLp, PiLp.add_apply, add_smul,
            Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [CommJordan.DiagJordan.smul_toLp, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.smul_sum, smul_smul] } := rfl

/-- Evaluation formula `polyhedralMap g x = ∑ i, x.toLp i • g i`. -/
@[simp] theorem polyhedralMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ}
    (g : Fin p → E) (x : CommJordan.DiagJordan p) : polyhedralMap g x = ∑ i, x.toLp i • g i := rfl

/-- The image of `symmetricCone (DiagJordan p)` under `polyhedralMap g` is `ProperCone.fgSpan g`.
-/
theorem polyhedralMap_image_symmetricCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} (g : Fin p → E) :
    polyhedralMap g '' (symmetricCone (CommJordan.DiagJordan p) : Set (CommJordan.DiagJordan p)) =
      (ProperCone.fgSpan g : Set E) := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_diagJordan_iff,
    ProperCone.mem_fgSpan_iff, polyhedralMap_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.toLp.ofLp, hx, hxy⟩,
    fun ⟨α, hα, hsum⟩ ↦ ⟨⟨WithLp.toLp 2 α⟩, hα, hsum⟩⟩

/-- Positive linear independence of `g` holds if and only if each generator is nonzero and
`ProperCone.fgSpan g` is salient. -/
theorem isPosLinIndep_iff_ne_zero_and_isSalient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} (g : Fin p → E) :
    IsPosLinIndep g ↔ (∀ i, g i ≠ 0) ∧ (ProperCone.fgSpan g).IsSalient := by
  classical
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hne, hsal⟩ α hα hsum i ↦ ?_⟩
  · have h1 := h (Pi.single i 1) (fun j ↦ by by_cases hj : j = i <;> simp [hj]) (by simp [hi]) i
    simp at h1
  · rw [ProperCone.isSalient_iff]; intro u hu hnu
    obtain ⟨α, hα, rfl⟩ := ProperCone.mem_fgSpan_iff.mp hu
    obtain ⟨β, hβ, hβeq⟩ := ProperCone.mem_fgSpan_iff.mp hnu
    have hsum0 := h (fun i ↦ α i + β i) (fun i ↦ add_nonneg (hα i) (hβ i)) (by
      simp only [add_smul, Finset.sum_add_distrib, hβeq, add_neg_cancel])
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : α i = 0 := by linarith [hα i, hβ i, hsum0 i]
      rw [hi, zero_smul]
  · by_contra hi0
    have hi_pos : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm hi0)
    have hmem : α i • g i ∈ ProperCone.fgSpan g :=
      (ProperCone.fgSpan g).smul_mem (ProperCone.gen_mem_fgSpan g i) (hα i)
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ α j • g j) (Finset.mem_univ i)
    rw [hsum] at hadd
    have hneg_eq : -(α i • g i) = ∑ j, (if j = i then (0 : ℝ) else α j) • g j := by
      have hf : ∑ j, (if j = i then (0 : ℝ) else α j) • g j =
          ∑ j ∈ Finset.univ.erase i, α j • g j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hf]; exact neg_eq_iff_add_eq_zero.mpr hadd
    have hneg_mem : -(α i • g i) ∈ ProperCone.fgSpan g := hneg_eq ▸
      ProperCone.mem_fgSpan_iff.mpr ⟨_, fun j ↦ by split_ifs <;> [exact le_rfl; exact hα j], rfl⟩
    exact hne i ((smul_eq_zero.mp (hsal hmem hneg_mem)).resolve_left hi_pos.ne')

/-- Any positively linearly independent finite family `g` yields a LISC representation of
`ProperCone.fgSpan g` via `polyhedralMap g`. -/
theorem isLiscRep_polyhedral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {g : Fin p → E} (hg : IsPosLinIndep g) :
    IsLiscRep (polyhedralMap g) (ProperCone.fgSpan g) := by
  have hns := (isPosLinIndep_iff_ne_zero_and_isSalient g).mp hg
  refine ⟨polyhedralMap_image_symmetricCone g, fun _ hc h0 ↦ ?_, hns.2⟩
  obtain ⟨i, rfl⟩ := isPrimitiveIdempotent_diagJordan_iff.mp hc
  have hgi : polyhedralMap g (CommJordan.DiagJordan.basisIdem i) = g i := by
    rw [polyhedralMap_apply, Finset.sum_eq_single i]
    · simp [CommJordan.DiagJordan.basisIdem_apply]
    · intro j _ hji; simp [CommJordan.DiagJordan.basisIdem_apply, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact hns.1 i (hgi ▸ h0)

/-- Every polyhedral cone generated by a positively linearly independent finite family is LISC. -/
theorem isLiscCone_polyhedral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {g : Fin p → E} (hg : IsPosLinIndep g) :
    IsLiscCone (ProperCone.fgSpan g) :=
  (isLiscRep_polyhedral hg).isLiscCone

end PolyhedralCones

/-! ### 3. The Schur Cone (`schurCone n`) -/

section SchurCones

private noncomputable def schurPrefixLM (n : ℕ) (k : Fin (n - 1)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, if i.1 ≤ k.1 then x i else 0
  map_add' x y := by
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private noncomputable def schurTotalLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, x i
  map_add' x y := by simp only [PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- The Schur cone `Q = {x ∈ ℝ^n | ∀ k < n - 1, ∑_{i ≤ k} x_i ≥ 0 ∧ ∑ i, x_i = 0}`. -/
noncomputable def schurCone (n : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier :=
    {x | (∀ k : Fin (n - 1), 0 ≤ ∑ i : Fin n, if i.1 ≤ k.1 then x i else 0) ∧
      ∑ i : Fin n, x i = 0}
  add_mem' {x y} hx hy := ⟨fun k ↦ by
      change 0 ≤ schurPrefixLM n k (x + y); rw [map_add]; exact add_nonneg (hx.1 k) (hy.1 k),
    by
      have hx2 : schurTotalLM n x = 0 := hx.2
      have hy2 : schurTotalLM n y = 0 := hy.2
      change schurTotalLM n (x + y) = 0; rw [map_add, hx2, hy2, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ by simp, by simp⟩
  smul_mem' c {x} hx := ⟨fun k ↦ by
      change 0 ≤ schurPrefixLM n k (c.1 • x); rw [map_smul, smul_eq_mul]
      exact mul_nonneg c.2 (hx.1 k),
    by
      have hx2 : schurTotalLM n x = 0 := hx.2
      change schurTotalLM n (c.1 • x) = 0; rw [map_smul, smul_eq_mul, hx2, mul_zero]⟩
  isClosed' := by
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ k, 0 ≤ schurPrefixLM n k x} := by
      rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ k, 0 ≤ schurPrefixLM n k x} =
        ⋂ k, {x | 0 ≤ schurPrefixLM n k x} by ext; simp]
      exact isClosed_iInter fun k ↦
        isClosed_le continuous_const (schurPrefixLM n k).continuous_of_finiteDimensional
    exact h1.inter (isClosed_eq (schurTotalLM n).continuous_of_finiteDimensional continuous_const)

/-- Definitional carrier equality for `schurCone n`. -/
theorem schurCone_def (n : ℕ) :
    (schurCone n : Set (EuclideanSpace ℝ (Fin n))) =
      {x | (∀ k : Fin (n - 1), 0 ≤ ∑ i : Fin n, if i.1 ≤ k.1 then x i else 0) ∧
        ∑ i : Fin n, x i = 0} := rfl

/-- Membership characterization for `schurCone n`. -/
@[simp, grind =]
theorem mem_schurCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ schurCone n ↔ (∀ k : Fin (n - 1), 0 ≤ ∑ i : Fin n, if i.1 ≤ k.1 then x i else 0) ∧
      ∑ i : Fin n, x i = 0 := .rfl

/-- Canonical generators `h_k = (1 / √2) (e_k - e_{k+1})` (`k : Fin (n - 1)`) of `schurCone n`. -/
noncomputable def schurGen (n : ℕ) (k : Fin (n - 1)) : EuclideanSpace ℝ (Fin n) :=
  (1 / Real.sqrt 2) •
    (EuclideanSpace.single ⟨k.1, by omega⟩ (1 : ℝ) - EuclideanSpace.single ⟨k.1 + 1, by omega⟩ 1)

/-- Definitional unfolding of `schurGen`. -/
theorem schurGen_def (n : ℕ) (k : Fin (n - 1)) :
    schurGen n k = (1 / Real.sqrt 2) •
      (EuclideanSpace.single ⟨k.1, by omega⟩ (1 : ℝ) -
        EuclideanSpace.single ⟨k.1 + 1, by omega⟩ 1) := rfl

/-- Linear generator map `H : DiagJordan (n - 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` for `schurCone n`.
-/
noncomputable def schurMap (n : ℕ) : CommJordan.DiagJordan (n - 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  polyhedralMap (schurGen n)

/-- Definitional unfolding of `schurMap`. -/
theorem schurMap_def (n : ℕ) : schurMap n = polyhedralMap (schurGen n) := rfl

private lemma sum_schurGen_prefix {n : ℕ} (k m : Fin (n - 1)) :
    schurPrefixLM n k (schurGen n m) = if m = k then 1 / Real.sqrt 2 else 0 := by
  have hsing : ∀ j : Fin n, schurPrefixLM n k (EuclideanSpace.single j (1 : ℝ)) =
      if j.1 ≤ k.1 then 1 else 0 := fun j ↦ by
    change (∑ i : Fin n, if i.1 ≤ k.1 then EuclideanSpace.single j (1 : ℝ) i else 0) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; split_ifs <;> simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp only [schurGen, map_smul, map_sub, smul_eq_mul, hsing]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hmk' : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
    split_ifs <;> simp_all <;> omega

private lemma sum_schurGen_total {n : ℕ} (m : Fin (n - 1)) :
    schurTotalLM n (schurGen n m) = 0 := by
  have hsing : ∀ j : Fin n, schurTotalLM n (EuclideanSpace.single j (1 : ℝ)) = 1 := fun j ↦ by
    change ∑ i : Fin n, EuclideanSpace.single j (1 : ℝ) i = 1
    rw [Finset.sum_eq_single j] <;> simp
  simp [schurGen, map_smul, map_sub, hsing]

private lemma sum_schurMap_prefix {n : ℕ} (y : CommJordan.DiagJordan (n - 1)) (k : Fin (n - 1)) :
    schurPrefixLM n k (schurMap n y) = y.toLp k / Real.sqrt 2 := by
  rw [schurMap, polyhedralMap_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, sum_schurGen_prefix]
  rw [Finset.sum_eq_single k]
  · simp [div_eq_mul_inv]
  · intro m _ hmk; simp [hmk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- `schurMap n` is injective for every `n : ℕ`. -/
theorem schurMap_injective (n : ℕ) : Function.Injective (schurMap n) := by
  rw [injective_iff_map_eq_zero]; intro y hy
  refine CommJordan.DiagJordan.ext (by
    ext k; have h0 := sum_schurMap_prefix y k; rw [hy, map_zero] at h0
    exact (div_eq_zero_iff.mp h0.symm).resolve_right (Real.sqrt_pos.mpr zero_lt_two).ne')

/-- The Schur generators `schurGen n` are positively linearly independent. -/
theorem isPosLinIndep_schurGen (n : ℕ) : IsPosLinIndep (schurGen n) := fun α _ hsum i ↦ by
  have hy : (⟨WithLp.toLp 2 α⟩ : CommJordan.DiagJordan (n - 1)) = 0 :=
    schurMap_injective n (by
      rw [schurMap_def, polyhedralMap_apply, map_zero]
      exact hsum)
  simpa using congrArg (fun z : CommJordan.DiagJordan (n - 1) ↦ z.toLp i) hy

private lemma schurMap_apply {n : ℕ} (y : CommJordan.DiagJordan (n - 1)) (i : Fin n) :
    schurMap n y i =
      (if h : i.1 < n - 1 then y.toLp ⟨i.1, h⟩ / Real.sqrt 2 else 0) -
        (if h : 0 < i.1 then y.toLp ⟨i.1 - 1, by omega⟩ / Real.sqrt 2 else 0) := by
  have hsum_ofLp : (schurMap n y).ofLp i =
      ∑ m : Fin (n - 1), y.toLp.ofLp m * (1 / Real.sqrt 2 *
        (EuclideanSpace.single (⟨m.1, by omega⟩ : Fin n) (1 : ℝ) i -
         EuclideanSpace.single (⟨m.1 + 1, by omega⟩ : Fin n) (1 : ℝ) i)) := by
    rw [schurMap, polyhedralMap_apply]
    change (∑ m : Fin (n - 1), y.toLp m • schurGen n m).ofLp i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [schurGen, smul_eq_mul]
  have h1 : ∀ m : Fin (n - 1),
      (EuclideanSpace.single (⟨m.1, by omega⟩ : Fin n) (1 : ℝ) i) =
        if m.1 = i.1 then 1 else 0 := fun m ↦ by
    simp only [PiLp.single_apply, Fin.ext_iff, eq_comm]
  have h2 : ∀ m : Fin (n - 1),
      (EuclideanSpace.single (⟨m.1 + 1, by omega⟩ : Fin n) (1 : ℝ) i) =
        if m.1 + 1 = i.1 then 1 else 0 := fun m ↦ by
    simp only [PiLp.single_apply, Fin.ext_iff, eq_comm]
  have hterm : ∀ m : Fin (n - 1),
      y.toLp.ofLp m * (1 / Real.sqrt 2 *
        (EuclideanSpace.single (⟨m.1, by omega⟩ : Fin n) (1 : ℝ) i -
         EuclideanSpace.single (⟨m.1 + 1, by omega⟩ : Fin n) (1 : ℝ) i)) =
        (if m.1 = i.1 then y.toLp m / Real.sqrt 2 else 0) -
          (if m.1 + 1 = i.1 then y.toLp m / Real.sqrt 2 else 0) := fun m ↦ by
    rw [h1, h2]; split_ifs <;> ring
  change (schurMap n y).ofLp i = _
  rw [hsum_ofLp, Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_sub_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1, h⟩]
      · simp
      · intro m _ hm; simp [show m.1 ≠ i.1 from fun heq ↦ hm (Fin.ext heq)]
      · intro hi'; exact (hi' (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun m _ ↦ by simp [show m.1 ≠ i.1 by omega]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h]
      · intro m _ hm
        simp [show m.1 + 1 ≠ i.1 from fun heq ↦ hm (Fin.ext (by dsimp; omega))]
      · intro hi'; exact (hi' (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun m _ ↦ by simp [show m.1 + 1 ≠ i.1 by omega]

/-- Exact identification `schurCone n = ProperCone.fgSpan (schurGen n)`. -/
theorem schurCone_eq_fgSpan (n : ℕ) : schurCone n = ProperCone.fgSpan (schurGen n) := by
  refine ProperCone.ext fun x ↦ ?_
  change x ∈ (schurCone n : Set _) ↔ x ∈ (ProperCone.fgSpan (schurGen n) : Set _)
  rw [← polyhedralMap_image_symmetricCone (schurGen n)]
  simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_diagJordan_iff, ← schurMap_def]
  change (∀ k : Fin (n - 1), 0 ≤ schurPrefixLM n k x) ∧ schurTotalLM n x = 0 ↔
    ∃ y, (∀ k, 0 ≤ y.toLp k) ∧ schurMap n y = x
  refine ⟨fun ⟨hpref, htot⟩ ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · let y : CommJordan.DiagJordan (n - 1) :=
      ⟨WithLp.toLp 2 fun k ↦ Real.sqrt 2 * schurPrefixLM n k x⟩
    refine ⟨y, fun k ↦ mul_nonneg (Real.sqrt_nonneg 2) (hpref k), ?_⟩
    have hrt : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    ext i; rw [schurMap_apply]
    have hdiv : ∀ k : Fin (n - 1), y.toLp k / Real.sqrt 2 = schurPrefixLM n k x := fun k ↦
      mul_div_cancel_left₀ _ hrt
    simp_rw [hdiv]
    by_cases hlt : i.1 < n - 1
    · by_cases hi0 : i.1 = 0
      · have h0lt : 0 < n - 1 := by omega
        simp only [hi0, h0lt, ↓reduceDIte, lt_self_iff_false, sub_zero, schurPrefixLM,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp [hi0]
        · intro j _ hji
          by_cases hj : j.1 ≤ 0
          · exact (hji (Fin.ext (by omega))).elim
          · simp [hj]
        · intro hi'; exact (hi' (Finset.mem_univ i)).elim
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        simp only [hlt, hpos, ↓reduceDIte, schurPrefixLM, LinearMap.coe_mk, AddHom.coe_mk,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp [show ¬ i.1 ≤ i.1 - 1 by omega]
        · intro j _ hji
          by_cases h1 : j.1 ≤ i.1 <;> by_cases h2 : j.1 ≤ i.1 - 1 <;>
            simp only [h1, h2, ↓reduceIte, sub_self, sub_zero, zero_sub]
          · exact (hji (Fin.ext (by omega))).elim
          · exact absurd (by omega : j.1 ≤ i.1) h1
        · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    · have hi_last : i.1 = n - 1 := by omega
      by_cases hpos : 0 < i.1
      · simp only [hlt, hpos, ↓reduceDIte, zero_sub, schurPrefixLM, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hsum0 : ∑ j : Fin n, x j = 0 := htot
        have hsplit : (∑ j : Fin n, if j.1 ≤ i.1 - 1 then x j else 0) + x i = ∑ j : Fin n, x j :=
          by
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i), add_comm]
          congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr (by ext j; simp [Finset.mem_erase]; omega) fun _ _ ↦ rfl
        linarith
      · simp only [hlt, hpos, ↓reduceDIte, sub_self]
        have hsum0 : ∑ j : Fin n, x j = 0 := htot
        rw [Finset.sum_eq_single i (fun j _ hji ↦ (hji (Fin.ext (by omega))).elim)
          (fun hi' ↦ (hi' (Finset.mem_univ i)).elim)] at hsum0
        exact hsum0.symm
  · rw [← hxy, sum_schurMap_prefix]; exact div_nonneg (hy k) (Real.sqrt_nonneg 2)
  · rw [← hxy, schurMap, polyhedralMap_apply, map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [map_smul, smul_eq_mul, sum_schurGen_total, mul_zero]

/-- Canonical LISC representation of `schurCone n` via `schurMap n`. -/
theorem isLiscRep_schurCone (n : ℕ) : IsLiscRep (schurMap n) (schurCone n) := by
  rw [schurCone_eq_fgSpan]; exact isLiscRep_polyhedral (isPosLinIndep_schurGen n)

/-- `schurCone n` is a LISC cone for every `n : ℕ`. -/
theorem isLiscCone_schurCone (n : ℕ) : IsLiscCone (schurCone n) :=
  (isLiscRep_schurCone n).isLiscCone

/-- For `n ≥ 2`, `schurCone n` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_schurCone {n : ℕ} (hn : 2 ≤ n) : IsNontrivialCone (schurCone n) := by
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : schurGen n k₀ ∈ schurCone n := by
      rw [schurCone_eq_fgSpan]; exact ProperCone.gen_mem_fgSpan _ _
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hmem
    simp only [schurGen, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, k₀, PiLp.zero_apply] at h0
    have hdiff := (mul_eq_zero.mp h0).resolve_left
      (one_div_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne')
    simp only [PiLp.single_apply] at hdiff
    norm_num at hdiff
  · have hmem : EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) ∈
        (⊤ : ProperCone ℝ _) := trivial
    rw [← htop, mem_schurCone_iff] at hmem
    have hsum : ∑ i : Fin n, EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) i = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp
    linarith [hmem.2]

end SchurCones

end Papers.arxiv_2310_00081
