module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.SflRdtFrame

/-!
# Algebraic Coordinate Decoupling and Stationary Dual Potential

Under standard Lean axioms, this module formalizes the Section 3 algebraic decoupling and
variational reduction of Stojnic (*Studying Hopfield models via fully lifted random duality
theory*, `arXiv:2312.00071v1`):
- the binary hypercube and unit sphere shells `hopfieldHypercubeSet n` and `hopfieldSphere m`,
  their compactness/nonemptiness/unit-norm properties, and the splitting of the core observable
  `sflD0 = sflD0Bin + sflD0Sph`;
- exact coordinate decoupling of `sflD0Bin = ∑_{i=1}^n |∑_{k=2}^{r+1} c_k h_i^{(k)}|` and the
  square-root trick quadratic bounds for `sflD0Sph`;
- product-space Parisi cascade additive decoupling `parisiCascadeSeq_prod_add` and
  `sflRdtPhi_prod_add`;
- the single-coordinate binary and spherical functionals `phiBin`, `phiSph`, the unified asymptotic
  dual potential `barPsiRd`, and the exact sign-reflection identity
  `barPsiRd α d p q c γSq (-1) = barPsiRd α d p q c (-γSq) 1`.

## Main declarations

- `Papers.«arxiv-2312.00071».hopfieldSphere`, `Papers.«arxiv-2312.00071».hopfieldHypercubeSet`.
- `Papers.«arxiv-2312.00071».sflD0BinCoord`, `Papers.«arxiv-2312.00071».sflD0Bin`,
  `Papers.«arxiv-2312.00071».sflD0SphCoord`, `Papers.«arxiv-2312.00071».sflD0Sph`,
  `Papers.«arxiv-2312.00071».sflD0Bin_eq_sum`, `Papers.«arxiv-2312.00071».sflRdtD0_hopfield_eq_add`,
  `Papers.«arxiv-2312.00071».sflD0Sph_le_quad`, `Papers.«arxiv-2312.00071».sflD0Sph_ge_quad`.
- `Papers.«arxiv-2312.00071».parisiCascadeSeq_prod_add`,
  `Papers.«arxiv-2312.00071».sflRdtPhi_prod_add`.
- `Papers.«arxiv-2312.00071».phiBin`, `Papers.«arxiv-2312.00071».phiSph`,
  `Papers.«arxiv-2312.00071».barPsiRd`, `Papers.«arxiv-2312.00071».neg_barPsiRd_pos_eq`,
  `Papers.«arxiv-2312.00071».barPsiRd_neg_eq`, `Papers.«arxiv-2312.00071».barPsiRd_sign_reflection`.

## Source correspondence

- `hopflrdt.tex` (`arXiv:2312.00071v1`, `\label{sec:prac}`):
  `\label{eq:prac1}`–`\label{eq:prac10}`, `\label{eq:prac13}`–`\label{eq:prac15}`,
  `\label{eq:prac29}`–`\label{eq:prac30}`, `\label{eq:negprac13}`,
  `\label{eq:negprac29}`–`\label{eq:negprac30}`.

## Formalization notes

- Displays `\label{eq:negprac24}`, `\label{eq:negprac26}`, `\label{eq:negprac29}`, and
  `\label{eq:negthmprac2eq1}` write an extra outer minus sign
  `barψ_{rd}(p, q, c, γ_{sq}, 1, 1, -1) = -barψ_{rd}(p, q, c, -γ_{sq}, 1, 1, 1)`; the true
  identity proved in `barPsiRd_sign_reflection` has `+` on the right-hand side.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Hopfield shells and observable splitting (`eq:prac1`–`eq:prac10`) -/

/-- Unit Euclidean sphere `Y = S^{m-1}` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def hopfieldSphere (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Metric.sphere 0 1

@[simp] lemma hopfieldSphere_def (m : ℕ) :
    hopfieldSphere m = Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := rfl

lemma hopfieldSphere_nonempty {m : ℕ} (hm : 0 < m) : (hopfieldSphere m).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), by simp [hopfieldSphere]⟩

lemma hopfieldSphere_isCompact (m : ℕ) : IsCompact (hopfieldSphere m) :=
  isCompact_sphere 0 1

lemma hopfieldSphere_norm_eq_one {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ hopfieldSphere m) : ‖y‖ = 1 :=
  mem_sphere_zero_iff_norm.mp hy

/-- Unit-norm binary hypercube `X = {-1/√n, 1/√n}^n` viewed as a subset of
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def hopfieldHypercubeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (hopfieldHypercube n : Set (EuclideanSpace ℝ (Fin n)))

@[simp] lemma hopfieldHypercubeSet_def (n : ℕ) :
    hopfieldHypercubeSet n = (hopfieldHypercube n : Set (EuclideanSpace ℝ (Fin n))) := rfl

lemma hopfieldHypercubeSet_nonempty (n : ℕ) : (hopfieldHypercubeSet n).Nonempty :=
  (hopfieldHypercube_nonempty n).to_set

lemma hopfieldHypercubeSet_isCompact (n : ℕ) : IsCompact (hopfieldHypercubeSet n) :=
  (hopfieldHypercube n).finite_toSet.isCompact

lemma hopfieldHypercubeSet_norm_eq_one {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ hopfieldHypercubeSet n) : ‖x‖ = 1 :=
  hopfieldHypercube_norm_eq_one hn hx

/-- Single-coordinate binary observable `D_i^{(bin)} = |∑_{k=2}^{r+1} c_k h_i^{(k)}|`. -/
@[expose] def sflD0BinCoord (d : ℕ) (q : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ) : ℝ :=
  |∑ k : Fin (d + 1), sflCk q k * h k|

lemma sflD0BinCoord_def (d : ℕ) (q : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ) :
    sflD0BinCoord d q h = |∑ k : Fin (d + 1), sflCk q k * h k| := rfl

/-- Total binary observable `D^{(bin)}(s)`. -/
@[expose] def sflD0Bin (d m n : ℕ) (q : Fin (d + 2) → ℝ) (s : ℝ)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  sSup ((fun x ↦ s * √(n : ℝ) * ⟪sflRdtHVec q (fun k ↦ (u k).2), x⟫) ''
    {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1})

/-- Single-coordinate spherical quadratic observable
`D_i^{(sph)} = (∑ b_k u_i^{(2,k)})^2 / (4 γ_{sq})`. -/
@[expose] def sflD0SphCoord (d : ℕ) (p : Fin (d + 2) → ℝ) (γSq : ℝ)
    (u1 : Fin (d + 1) → ℝ) : ℝ :=
  (∑ k : Fin (d + 1), sflBk p k * u1 k) ^ 2 / (4 * γSq)

lemma sflD0SphCoord_def (d : ℕ) (p : Fin (d + 2) → ℝ) (γSq : ℝ) (u1 : Fin (d + 1) → ℝ) :
    sflD0SphCoord d p γSq u1 = (∑ k : Fin (d + 1), sflBk p k * u1 k) ^ 2 / (4 * γSq) := rfl

/-- Total spherical observable `D^{(sph)}(s) = s √n ‖uVec‖₂`. -/
@[expose] def sflD0Sph (d m n : ℕ) (p : Fin (d + 2) → ℝ) (s : ℝ)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖

lemma sflD0Sph_def (d m n : ℕ) (p : Fin (d + 2) → ℝ) (s : ℝ)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
    sflD0Sph d m n p s u = s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖ := rfl

/-- Exact binary coordinate decoupling: for `n ≥ 1` and `s ∈ {1, -1}`,
`D^{(bin)}(s) = ∑_{i=1}^n |∑_{k=2}^{r+1} c_k h_i^{(k)}|`, independent of the sign `s`. -/
theorem sflD0Bin_eq_sum {d m n : ℕ} (hn : 0 < n) (q : Fin (d + 2) → ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
    sflD0Bin d m n q s u = ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hset : {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1} = hopfieldHypercubeSet n := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hopfieldHypercubeSet_norm_eq_one hn hx⟩⟩
  let w : Fin n → ℝ := fun i ↦ ∑ k : Fin (d + 1), sflCk q k * (u k).2 i
  have hcorner (σ : Fin n → Bool) :
      s * √(n : ℝ) * ⟪sflRdtHVec q (fun k ↦ (u k).2), hopfieldHypercubeVec n σ⟫ =
        ∑ i : Fin n, (s * w i) * ProbabilityTheory.isingSpin (σ i) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (sflRdtHVec q (fun k ↦ (u k).2)).ofLp i = w i := rfl
    have hvec : (hopfieldHypercubeVec n σ).ofLp i =
        ProbabilityTheory.isingSpin (σ i) / √(n : ℝ) := rfl
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hcoord, hvec]
    calc s * √(n : ℝ) * (ProbabilityTheory.isingSpin (σ i) / √(n : ℝ) * w i)
        = (s * w i) * ProbabilityTheory.isingSpin (σ i) * (√(n : ℝ) / √(n : ℝ)) := by ring
      _ = (s * w i) * ProbabilityTheory.isingSpin (σ i) := by
          rw [div_self hsqrt_pos.ne', mul_one]
  have hterm_le (i : Fin n) (b : Bool) :
      (s * w i) * ProbabilityTheory.isingSpin b ≤ sflD0BinCoord d q (fun k ↦ (u k).2 i) := by
    have habs : |s * w i| = sflD0BinCoord d q (fun k ↦ (u k).2 i) := by
      rw [abs_mul, sflD0BinCoord_def]
      rcases hs with rfl | rfl <;> simp [w]
    rw [← habs]
    cases b <;> simp only [ProbabilityTheory.isingSpin_def, Bool.false_eq_true, ↓reduceIte,
      mul_neg, mul_one]
    · exact neg_le_abs (s * w i)
    · exact le_abs_self (s * w i)
  rw [sflD0Bin, hset]
  refine le_antisymm (csSup_le ((hopfieldHypercubeSet_nonempty n).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp only
    rw [hcorner σ]
    exact Finset.sum_le_sum fun i _ ↦ hterm_le i (σ i)
  · let σ_opt : Fin n → Bool := fun i ↦ decide (0 ≤ s * w i)
    have hx_opt : hopfieldHypercubeVec n σ_opt ∈ hopfieldHypercubeSet n :=
      Finset.mem_image.mpr ⟨σ_opt, Finset.mem_univ _, rfl⟩
    have hopt_val : ∑ i : Fin n, (s * w i) * ProbabilityTheory.isingSpin (σ_opt i) =
        ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have habs : |s * w i| = sflD0BinCoord d q (fun k ↦ (u k).2 i) := by
        rw [abs_mul, sflD0BinCoord_def]
        rcases hs with rfl | rfl <;> simp [w]
      rw [← habs]
      dsimp only [σ_opt]
      by_cases hnonneg : 0 ≤ s * w i
      · simp [hnonneg, abs_of_nonneg hnonneg]
      · push Not at hnonneg
        simp [not_le.mpr hnonneg, abs_of_neg hnonneg]
    have hbdd : BddAbove ((fun x ↦ s * √(n : ℝ) *
        ⟪sflRdtHVec q (fun k ↦ (u k).2), x⟫) '' hopfieldHypercubeSet n) :=
      ((hopfieldHypercube n).finite_toSet.image _).bddAbove
    refine le_trans (le_of_eq hopt_val.symm) (le_csSup hbdd ⟨_, hx_opt, ?_⟩)
    exact hcorner σ_opt

/-- Exact splitting of `sflRdtD0` into binary and spherical components on the Hopfield shells. -/
theorem sflRdtD0_hopfield_eq_add {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p q : Fin (d + 2) → ℝ) (s : ℝ)
    (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
    sflD0 d m n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere m) p q 1 1 s u =
      sflD0Bin d m n q s u + sflD0Sph d m n p s u := by
  have hy_set : {y ∈ hopfieldSphere m | ‖y‖ = 1} = hopfieldSphere m := by
    ext y
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, hopfieldSphere_norm_eq_one hy⟩⟩
  let hVec := sflRdtHVec q (fun k ↦ (u k).2)
  let uVec := sflRdtUVec p (fun k ↦ (u k).1)
  have hinner_y (x : EuclideanSpace ℝ (Fin n)) :
      sSup ((fun y ↦ (0 : ℝ) + √(n : ℝ) * 1 * ⟪hVec, x⟫ + √(n : ℝ) * 1 * ⟪y, uVec⟫) ''
          {y ∈ hopfieldSphere m | ‖y‖ = 1}) =
        √(n : ℝ) * ⟪hVec, x⟫ + √(n : ℝ) * ‖uVec‖ := by
    rw [hy_set]
    have hbdd : BddAbove ((fun y : EuclideanSpace ℝ (Fin m) ↦
        (0 : ℝ) + √(n : ℝ) * 1 * ⟪hVec, x⟫ + √(n : ℝ) * 1 * ⟪y, uVec⟫) '' hopfieldSphere m) := by
      refine ⟨√(n : ℝ) * ⟪hVec, x⟫ + √(n : ℝ) * ‖uVec‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hyn : ‖y‖ = 1 := hopfieldSphere_norm_eq_one hy
      have hcs : ⟪y, uVec⟫ ≤ ‖uVec‖ :=
        (real_inner_le_norm y uVec).trans_eq (by rw [hyn, one_mul])
      linarith [mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg n)]
    refine le_antisymm (csSup_le ((hopfieldSphere_nonempty hm).image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      have hyn : ‖y‖ = 1 := hopfieldSphere_norm_eq_one hy
      have hcs : ⟪y, uVec⟫ ≤ ‖uVec‖ :=
        (real_inner_le_norm y uVec).trans_eq (by rw [hyn, one_mul])
      linarith [mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg n)]
    · by_cases hu : uVec = 0
      · obtain ⟨y₀, hy₀⟩ := hopfieldSphere_nonempty hm
        refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
        simp [hu]
      · have hnorm : 0 < ‖uVec‖ := norm_pos_iff.mpr hu
        have hy_opt : ‖uVec‖⁻¹ • uVec ∈ hopfieldSphere m := by
          rw [hopfieldSphere_def, mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
        refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨_, hy_opt, rfl⟩)
        simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, zero_add, mul_one]
        field_simp [hnorm.ne']
  change sSup ((fun x ↦ s * sSup ((fun y ↦ (0 : ℝ) + √(n : ℝ) * 1 * ⟪hVec, x⟫ +
      √(n : ℝ) * 1 * ⟪y, uVec⟫) '' {y ∈ hopfieldSphere m | ‖y‖ = 1})) ''
    {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1}) = _
  simp_rw [hinner_y]
  have hset_x : {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1} = hopfieldHypercubeSet n := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hopfieldHypercubeSet_norm_eq_one hn hx⟩⟩
  have hshift : ((fun x ↦ s * (√(n : ℝ) * ⟪hVec, x⟫ + √(n : ℝ) * ‖uVec‖)) ''
      {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1}) =
      (fun v ↦ v + s * √(n : ℝ) * ‖uVec‖) ''
        ((fun x ↦ s * √(n : ℝ) * ⟪hVec, x⟫) '' {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1}) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s * √(n : ℝ) * ⟪hVec, x⟫, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩
  have hne_bin : ((fun x ↦ s * √(n : ℝ) * ⟪hVec, x⟫) ''
      {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1}).Nonempty := by
    rw [hset_x]; exact (hopfieldHypercubeSet_nonempty n).image _
  have hbdd_bin : BddAbove ((fun x ↦ s * √(n : ℝ) * ⟪hVec, x⟫) ''
      {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1}) := by
    rw [hset_x]; exact ((hopfieldHypercube n).finite_toSet.image _).bddAbove
  have hbdd_shift : BddAbove ((fun v ↦ v + s * √(n : ℝ) * ‖uVec‖) ''
      ((fun x ↦ s * √(n : ℝ) * ⟪hVec, x⟫) '' {x ∈ hopfieldHypercubeSet n | ‖x‖ = 1})) := by
    obtain ⟨B, hB⟩ := hbdd_bin
    exact ⟨B + s * √(n : ℝ) * ‖uVec‖, by rintro _ ⟨v, hv, rfl⟩; exact add_le_add_left (hB hv) _⟩
  rw [hshift, sflD0Bin, sflD0Sph_def]
  refine le_antisymm (csSup_le (hne_bin.image _) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact add_le_add_left (le_csSup hbdd_bin hv) _
  · rw [← le_sub_iff_add_le]
    refine csSup_le hne_bin fun v hv ↦ ?_
    rw [le_sub_iff_add_le]
    exact le_csSup hbdd_shift ⟨v, hv, rfl⟩

/-- Square-root trick quadratic upper bound at `s = 1`:
for `n ≥ 1` and `γSq > 0`, `D^{(sph)}(1) ≤ ∑_{i=1}^m D_i^{(sph)} + γ_{sq} n`. -/
theorem sflD0Sph_le_quad {d m n : ℕ} (hn : 0 < n) (p : Fin (d + 2) → ℝ)
    {γSq : ℝ} (hγ : 0 < γSq) (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
    sflD0Sph d m n p 1 u ≤
      (∑ i : Fin m, sflD0SphCoord d p γSq (fun k ↦ (u k).1 i)) + γSq * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4 : 0 < 4 * γSq := by positivity
  have hnorm : ‖sflRdtUVec p (fun k ↦ (u k).1)‖ ^ 2 =
      ∑ i : Fin m, (∑ k : Fin (d + 1), sflBk p k * (u k).1 i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (sflRdtUVec p (fun k ↦ (u k).1)).ofLp i =
        ∑ k : Fin (d + 1), sflBk p k * (u k).1 i := rfl
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hcoord]
  rw [sflD0Sph_def, one_mul, ← sub_nonneg]
  have hid : (∑ i : Fin m, sflD0SphCoord d p γSq (fun k ↦ (u k).1 i)) + γSq * (n : ℝ) -
      √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖ =
      (‖sflRdtUVec p (fun k ↦ (u k).1)‖ - 2 * γSq * √(n : ℝ)) ^ 2 / (4 * γSq) := by
    simp only [sflD0SphCoord_def, ← Finset.sum_div, ← hnorm]
    have hsn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [h4.ne']
    nlinarith [hsn]
  rw [hid]
  positivity

/-- Square-root trick quadratic lower bound at `s = -1`:
for `n ≥ 1` and `γSq > 0`, `-(∑_{i=1}^m D_i^{(sph)} + γ_{sq} n) ≤ D^{(sph)}(-1)`. -/
theorem sflD0Sph_ge_quad {d m n : ℕ} (hn : 0 < n) (p : Fin (d + 2) → ℝ)
    {γSq : ℝ} (hγ : 0 < γSq) (u : Fin (d + 1) → (Fin m → ℝ) × (Fin n → ℝ)) :
    -((∑ i : Fin m, sflD0SphCoord d p γSq (fun k ↦ (u k).1 i)) + γSq * (n : ℝ)) ≤
      sflD0Sph d m n p (-1) u := by
  have hpos := sflD0Sph_le_quad hn p hγ u
  rw [sflD0Sph_def, one_mul] at hpos
  rw [sflD0Sph_def]
  linarith

/-! ### 2. Product-space Parisi decoupling (`eq:prac1`, `eq:prac13`–`eq:prac15`) -/

private theorem parisiCascadeSeq_prod_add_aux :
    ∀ {k : ℕ} {Ω₁ Ω₂ : Fin k → Type*} [∀ i, MeasurableSpace (Ω₁ i)]
      [∀ i, MeasurableSpace (Ω₂ i)]
      (μ₁ : ∀ i, Measure (Ω₁ i)) [∀ i, IsProbabilityMeasure (μ₁ i)]
      (μ₂ : ∀ i, Measure (Ω₂ i)) [∀ i, IsProbabilityMeasure (μ₂ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0)
      {F₁ : (∀ i, Ω₁ i) → ℝ} {F₂ : (∀ i, Ω₂ i) → ℝ}
      (_ : ParisiCascadeIntegrable μ₁ m F₁) (_ : ParisiCascadeIntegrable μ₂ m F₂),
      ParisiCascadeIntegrable (fun i ↦ (μ₁ i).prod (μ₂ i)) m
          (fun w ↦ F₁ (fun i ↦ (w i).1) + F₂ (fun i ↦ (w i).2)) ∧
        parisiCascadeSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m
            (fun w ↦ F₁ (fun i ↦ (w i).1) + F₂ (fun i ↦ (w i).2)) =
          parisiCascadeSeq μ₁ m F₁ + parisiCascadeSeq μ₂ m F₂
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨trivial, by simp only [parisiCascadeSeq_zero]; congr 1 <;> (congr 1; ext i; exact i.elim0)⟩
  | k + 1, Ω₁, Ω₂, _, _, μ₁, _, μ₂, _, m, hm, F₁, F₂, hF₁, hF₂ => by
      let μ₁' := fun i : Fin k ↦ μ₁ i.succ
      let μ₂' := fun i : Fin k ↦ μ₂ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      let g₁ : Ω₁ 0 → ℝ := fun u₁ ↦ parisiCascadeSeq μ₁' m' fun v₁ ↦ F₁ (Fin.cons u₁ v₁)
      let g₂ : Ω₂ 0 → ℝ := fun u₂ ↦ parisiCascadeSeq μ₂' m' fun v₂ ↦ F₂ (Fin.cons u₂ v₂)
      have ih (u₀ : Ω₁ 0 × Ω₂ 0) :
          ParisiCascadeIntegrable (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
              (fun v ↦ F₁ (Fin.cons u₀.1 fun i ↦ (v i).1) +
                F₂ (Fin.cons u₀.2 fun i ↦ (v i).2)) ∧
            parisiCascadeSeq (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
                (fun v ↦ F₁ (Fin.cons u₀.1 fun i ↦ (v i).1) +
                  F₂ (Fin.cons u₀.2 fun i ↦ (v i).2)) =
              g₁ u₀.1 + g₂ u₀.2 :=
        parisiCascadeSeq_prod_add_aux μ₁' μ₂' m' (fun i ↦ hm i.succ) (hF₁.1 u₀.1) (hF₂.1 u₀.2)
      have harg (u₀ : Ω₁ 0 × Ω₂ 0) :
          (fun v : ∀ i, Ω₁ i.succ × Ω₂ i.succ ↦
              F₁ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).1) +
                F₂ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).2)) =
            fun v ↦ F₁ (Fin.cons u₀.1 fun i ↦ (v i).1) +
              F₂ (Fin.cons u₀.2 fun i ↦ (v i).2) := by
        ext v
        congr 1 <;> (congr 1; ext j; refine Fin.cases rfl (fun _ ↦ rfl) j)
      have hint_prod : Integrable (fun u₀ : Ω₁ 0 × Ω₂ 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
            (fun v ↦ F₁ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).1) +
              F₂ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).2))))
          ((μ₁ 0).prod (μ₂ 0)) := by
        rw [show (fun u₀ : Ω₁ 0 × Ω₂ 0 ↦ Real.exp (m 0 *
            parisiCascadeSeq (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
              (fun v ↦ F₁ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).1) +
                F₂ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).2)))) =
            fun u₀ ↦ Real.exp (m 0 * g₁ u₀.1) * Real.exp (m 0 * g₂ u₀.2) by
          ext u₀; rw [harg u₀, (ih u₀).2, mul_add, Real.exp_add]]
        exact hF₁.2.mul_prod hF₂.2
      refine ⟨⟨fun u₀ ↦ by dsimp only; rw [harg u₀]; exact (ih u₀).1, hint_prod⟩, ?_⟩
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ, parisiCascadeSeq_succ,
        parisiLogMoment_def, parisiLogMoment_def, parisiLogMoment_def]
      have hmul : (∫ u₀ : Ω₁ 0 × Ω₂ 0, Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
            (fun v ↦ F₁ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).1) +
              F₂ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).2)))
          ∂((μ₁ 0).prod (μ₂ 0))) =
          (∫ u₁ : Ω₁ 0, Real.exp (m 0 * g₁ u₁) ∂(μ₁ 0)) *
            (∫ u₂ : Ω₂ 0, Real.exp (m 0 * g₂ u₂) ∂(μ₂ 0)) := by
        rw [show (fun u₀ : Ω₁ 0 × Ω₂ 0 ↦ Real.exp (m 0 *
            parisiCascadeSeq (fun i ↦ (μ₁' i).prod (μ₂' i)) m'
              (fun v ↦ F₁ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).1) +
                F₂ (fun j ↦ (Fin.cons (α := fun i ↦ Ω₁ i × Ω₂ i) u₀ v j).2)))) =
            fun u₀ ↦ Real.exp (m 0 * g₁ u₀.1) * Real.exp (m 0 * g₂ u₀.2) by
          ext u₀; rw [harg u₀, (ih u₀).2, mul_add, Real.exp_add]]
        exact integral_prod_mul (fun u₁ ↦ Real.exp (m 0 * g₁ u₁)) (fun u₂ ↦ Real.exp (m 0 * g₂ u₂))
      have hint_pos₁ : 0 < ∫ u₁ : Ω₁ 0, Real.exp (m 0 * g₁ u₁) ∂(μ₁ 0) := by
        simpa [mgf] using mgf_pos hF₁.2
      have hint_pos₂ : 0 < ∫ u₂ : Ω₂ 0, Real.exp (m 0 * g₂ u₂) ∂(μ₂ 0) := by
        simpa [mgf] using mgf_pos hF₂.2
      rw [hmul, Real.log_mul hint_pos₁.ne' hint_pos₂.ne', mul_add]

/-- **Additive decoupling of `parisiCascadeSeq` across independent product coordinates**. -/
theorem parisiCascadeSeq_prod_add {k : ℕ} {Ω₁ Ω₂ : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    (μ₁ : ∀ i, Measure (Ω₁ i)) [∀ i, IsProbabilityMeasure (μ₁ i)]
    (μ₂ : ∀ i, Measure (Ω₂ i)) [∀ i, IsProbabilityMeasure (μ₂ i)]
    (m : Fin k → ℝ) (hm : ∀ i, m i ≠ 0)
    {F₁ : (∀ i, Ω₁ i) → ℝ} {F₂ : (∀ i, Ω₂ i) → ℝ}
    (hF₁ : ParisiCascadeIntegrable μ₁ m F₁) (hF₂ : ParisiCascadeIntegrable μ₂ m F₂) :
    parisiCascadeSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m
        (fun w ↦ F₁ (fun i ↦ (w i).1) + F₂ (fun i ↦ (w i).2)) =
      parisiCascadeSeq μ₁ m F₁ + parisiCascadeSeq μ₂ m F₂ :=
  (parisiCascadeSeq_prod_add_aux μ₁ μ₂ m hm hF₁ hF₂).2

/-- Additive decoupling of `sflRdtPhi` across independent `u` and `h` Gaussian coordinates. -/
theorem sflRdtPhi_prod_add {d m n : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c)
    {F₁ : (Fin (d + 1) → Fin m → ℝ) → ℝ} {F₂ : (Fin (d + 1) → Fin n → ℝ) → ℝ}
    (hF₁ : ∀ u_out : Fin m → ℝ,
      ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out)))
    (hF₂ : ∀ h_out : Fin n → ℝ,
      ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out)))
    (hint₁ : Integrable (fun u_out : Fin m → ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out)))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
    (hint₂ : Integrable (fun h_out : Fin n → ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out)))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :
    sflRdtPhi d m n c (fun u ↦ F₁ (fun k ↦ (u k).1) + F₂ (fun k ↦ (u k).2)) =
      sflRdtPhi d m n c (fun u ↦ F₁ (fun k ↦ (u k).1)) +
        sflRdtPhi d m n c (fun u ↦ F₂ (fun k ↦ (u k).2)) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := inferInstance
  have hinner (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
        (fun v ↦ F₁ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
            (fun j ↦ v (Fin.rev j)) u_out k).1) +
          F₂ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
            (fun j ↦ v (Fin.rev j)) u_out k).2)) =
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out.1)) +
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) u_out.2)) := by
    have hfun : (fun v : Fin d → (Fin m → ℝ) × (Fin n → ℝ) ↦
          F₁ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
              (fun j ↦ v (Fin.rev j)) u_out k).1) +
            F₂ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
              (fun j ↦ v (Fin.rev j)) u_out k).2)) =
        fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
            (fun j ↦ (v (Fin.rev j)).1) u_out.1) +
          F₂ (Fin.snoc (α := fun _ ↦ Fin n → ℝ)
            (fun j ↦ (v (Fin.rev j)).2) u_out.2) := by
      ext v
      congr 1 <;> (congr 1; funext k; refine Fin.lastCases (by simp) (fun j ↦ by simp) k)
    rw [hfun]
    exact parisiCascadeSeq_prod_add
      (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_ne_zero h)
      (hF₁ u_out.1) (hF₂ u_out.2)
  rw [sflRdtPhi_fst_eq h F₁, sflRdtPhi_snd_eq h F₂]
  change (∫ u_out : (Fin m → ℝ) × (Fin n → ℝ),
      parisiCascadeSeq (fun _ : Fin d ↦ sflRdtLevelMeasure m n) (sflRdtInnerExp c)
        (fun v ↦ F₁ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
            (fun j ↦ v (Fin.rev j)) u_out k).1) +
          F₂ (fun k ↦ (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ))
            (fun j ↦ v (Fin.rev j)) u_out k).2))
      ∂(sflRdtLevelMeasure m n)) = _
  simp_rw [hinner]
  rw [sflRdtLevelMeasure_def,
    integral_add (hint₁.comp_fst (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (hint₂.comp_snd (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)),
    integral_fun_fst (fun u_out : Fin m → ℝ ↦ parisiCascadeSeq
      (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out))),
    integral_fun_snd (fun u_out : Fin n → ℝ ↦ parisiCascadeSeq
      (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) u_out))),
    probReal_univ, probReal_univ, one_smul, one_smul]

/-- Single-coordinate binary Parisi cascade functional `φ(D_1^{(bin)}(c_k(p, q)), c)`. -/
@[expose] def phiBin (d : ℕ) (q c : Fin (d + 2) → ℝ) : ℝ :=
  ∫ z_out : ℝ,
    parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (fun v ↦ |sflCk q (Fin.last d) * z_out +
        ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|)
    ∂(gaussianReal 0 1)

lemma phiBin_def (d : ℕ) (q c : Fin (d + 2) → ℝ) :
    phiBin d q c =
      ∫ z_out : ℝ,
        parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
          (fun v ↦ |sflCk q (Fin.last d) * z_out +
            ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|)
        ∂(gaussianReal 0 1) := rfl

/-- Single-coordinate closed-form spherical Parisi cascade functional
`φ(D_1^{(sph)}(b_k(p, q)), c)`. -/
@[expose] def phiSph (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq s : ℝ) : ℝ :=
  parisiThetaLogSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
    p (Fin.castSucc (Fin.last d)) /
      (2 * parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))

lemma phiSph_def (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    phiSph d p c γSq s =
      parisiThetaLogSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
        p (Fin.castSucc (Fin.last d)) /
          (2 * parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) := rfl

lemma sflRdtSphQuad_eq_add_phiSph (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    sflRdtSphQuad α d p c γSq s = s * γSq + α * phiSph d p c γSq s := rfl

/-! ### 3. Unified dual potential `barPsiRd` and sign-reflection (`eq:prac13`, `eq:negprac13`) -/

/-- Asymptotic fully lifted random dual potential `barψ_{rd}(p, q, c, γ_{sq}, 1, 1, s)`. -/
@[expose] def barPsiRd (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
    phiBin d q c - sflRdtSphQuad α d p c γSq s

lemma barPsiRd_def (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    barPsiRd α d p q c γSq s =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - sflRdtSphQuad α d p c γSq s := rfl

/-- Explicit `s = +1` expansion of `-barψ_{rd}`. -/
theorem neg_barPsiRd_pos_eq (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq : ℝ) :
    -barPsiRd α d p q c γSq 1 =
      -(1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) +
        phiBin d q c + γSq +
        α * (parisiThetaLogSum (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c) +
          p (Fin.castSucc (Fin.last d)) /
            (2 * parisiThetaSeq (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c))) := by
  rw [barPsiRd_def, sflRdtSphQuad_eq_add_phiSph, phiSph_def]
  simp only [one_mul]
  ring

/-- Explicit `s = -1` expansion of `barψ_{rd}`. -/
theorem barPsiRd_neg_eq (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq : ℝ) :
    barPsiRd α d p q c γSq (-1) =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c + γSq -
        α * (parisiThetaLogSum (-2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c) +
          p (Fin.castSucc (Fin.last d)) /
            (2 * parisiThetaSeq (-2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c))) := by
  rw [barPsiRd_def, sflRdtSphQuad_eq_add_phiSph, phiSph_def]
  have hneg : (-1 : ℝ) * (2 * γSq) = -2 * γSq := by ring
  rw [hneg]
  ring

/-- Exact sign-reflection symmetry between positive and negative Hopfield dual potentials:
`barψ_{rd}(p, q, c, γ_{sq}, 1, 1, -1) = barψ_{rd}(p, q, c, -γ_{sq}, 1, 1, 1)`. -/
theorem barPsiRd_sign_reflection (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq : ℝ) :
    barPsiRd α d p q c γSq (-1) = barPsiRd α d p q c (-γSq) 1 := by
  rw [barPsiRd_def, barPsiRd_def, ProbabilityTheory.sflRdtSphQuad_sign_reflection]

end Papers.arxiv_2312_00071

