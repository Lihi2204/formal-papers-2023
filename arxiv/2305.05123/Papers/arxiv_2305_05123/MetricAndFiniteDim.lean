module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs

import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Metric Geometry, Finite-Dimensional Wigner Rigidity, and OSP/COSP Lemmas

Formalization of the compact-metric results, finite-dimensional Wigner characterizations,
pure-state trace/distance identities, OSP/COSP and orthonormal-basis equivalences, and
projection-domination lemmas from Michiya Mori and Peter Šemrl, *"Nonexpansive and
noncontractive mappings on the set of quantum pure states"* (`arXiv:2305.05123v1`).

## Main declarations

- `Papers.arxiv_2305_05123.surjective_isometry_of_noncontractive_of_compactSpace`,
  `Papers.arxiv_2305_05123.bijective_isometry_of_surjective_nonexpansive_of_compactSpace`
  (Theorem 1.1).
- `Papers.arxiv_2305_05123.isWignerSymmetry_of_noncontractive_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.isWignerSymmetry_of_surjective_nonexpansive_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.isWignerSymmetry_of_injective_nonexpansive_of_finiteDimensional`
  (Corollary 1.2).
- `Papers.arxiv_2305_05123.operatorTrace_pureStateVec_mul_pureStateVec`,
  `Papers.arxiv_2305_05123.dist_pureStateVec_eq_sqrt` (Lemma 2.2).
- `Papers.arxiv_2305_05123.exists_hilbertBasis_of_isCOSP`,
  `Papers.arxiv_2305_05123.finite_and_card_le_of_isOSP_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.finite_and_card_eq_of_isCOSP_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.isCOSP_of_isOSP_of_card_eq_finrank`.
- `Papers.arxiv_2305_05123.isOSP_preimage_of_isNonexpansive`,
  `Papers.arxiv_2305_05123.le_sum_of_isNonexpansive_of_le_sum`,
  `Papers.arxiv_2305_05123.le_sum_finset_of_isNonexpansive_of_le_sum` (Lemma 2.3).
- `Papers.arxiv_2305_05123.exists_isOSPSet_isCOSPSet_image_iff`,
  `Papers.arxiv_2305_05123.exists_isOSP_isCOSP_comp_iff`,
  `Papers.arxiv_2305_05123.exists_isCOSPSet_isCOSPSet_image_iff_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.exists_isCOSP_isCOSP_comp_iff_of_finiteDimensional`
  (Corollary 2.4).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Theorem 1.1,
  Corollary 1.2, Section 1 COSP/ONB characterization (lines 139–140), Lemma 2.2, Lemma 2.3, and
  Corollary 2.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05123

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace PaperLib.ContinuousLinearMap

universe u

/-! ### Compact Metric Self-Maps (Theorem 1.1) -/

section CompactMetric

private lemma isNoncontractive_iterate {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : IsNoncontractive f) (n : ℕ) : IsNoncontractive (f^[n]) := by
  rw [isNoncontractive_iff] at hf ⊢
  induction n with
  | zero =>
      intro x y
      simp
  | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (ih x y).trans (hf _ _)

private lemma exists_iterate_pair_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k m : ℕ, k < m ∧ dist (f^[k] x) (f^[m] x) < ε ∧ dist (f^[k] y) (f^[m] y) < ε := by
  let seq : ℕ → X × X := fun n ↦ (f^[n] x, f^[n] y)
  obtain ⟨a, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
  have hcauchy : CauchySeq (seq ∘ φ) := hφ_tendsto.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
  refine ⟨φ N, φ (N + 1), hφ_mono (Nat.lt_succ_self N), ?_, ?_⟩
  · have hprod := hN N le_rfl (N + 1) (Nat.le_succ N)
    exact (le_max_left _ _).trans_lt hprod
  · have hprod := hN N le_rfl (N + 1) (Nat.le_succ N)
    exact (le_max_right _ _).trans_lt hprod

/-- Every noncontractive self-map of a compact metric space is a bijective isometry. -/
theorem surjective_isometry_of_noncontractive_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : IsNoncontractive f) :
    Function.Bijective f ∧ Isometry f := by
  have hf' : ∀ x y : X, dist x y ≤ dist (f x) (f y) := (isNoncontractive_iff f).mp hf
  have hisom : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro x y
    refine le_antisymm ?_ (hf' x y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, m, hkm, hkx, hky⟩ := exists_iterate_pair_dist_lt f x y (half_pos hε)
    let r : ℕ := m - k
    have hr_pos : 0 < r := Nat.sub_pos_of_lt hkm
    have hmk : k + r = m := Nat.add_sub_of_le hkm.le
    have hrx : dist x (f^[r] x) < ε / 2 := by
      have hnc := (isNoncontractive_iff _).mp (isNoncontractive_iterate hf k) x (f^[r] x)
      rw [← Function.iterate_add_apply, hmk] at hnc
      exact hnc.trans_lt hkx
    have hry : dist y (f^[r] y) < ε / 2 := by
      have hnc := (isNoncontractive_iff _).mp (isNoncontractive_iterate hf k) y (f^[r] y)
      rw [← Function.iterate_add_apply, hmk] at hnc
      exact hnc.trans_lt hky
    have hfr : dist (f x) (f y) ≤ dist (f^[r] x) (f^[r] y) := by
      have hnc := (isNoncontractive_iff _).mp (isNoncontractive_iterate hf (r - 1)) (f x) (f y)
      have hr1 : (r - 1).succ = r := Nat.sub_add_cancel hr_pos
      rw [← Function.iterate_succ_apply f (r - 1) x, ← Function.iterate_succ_apply f (r - 1) y,
        hr1] at hnc
      exact hnc
    refine le_of_lt ?_
    calc dist (f x) (f y) ≤ dist (f^[r] x) (f^[r] y) := hfr
      _ ≤ dist (f^[r] x) x + dist x (f^[r] y) := dist_triangle _ _ _
      _ ≤ dist (f^[r] x) x + (dist x y + dist y (f^[r] y)) := by
          gcongr
          exact dist_triangle _ _ _
      _ < ε / 2 + (dist x y + ε / 2) := by
          rw [dist_comm (f^[r] x) x]
          gcongr
      _ = dist x y + ε := by ring
  have hdense : Dense (Set.range f) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨k, m, hkm, hkx, _⟩ := exists_iterate_pair_dist_lt f x x hε
    let r : ℕ := m - k
    have hr_pos : 0 < r := Nat.sub_pos_of_lt hkm
    have hmk : k + r = m := Nat.add_sub_of_le hkm.le
    have hrx : dist x (f^[r] x) < ε := by
      have hnc := (isNoncontractive_iff _).mp (isNoncontractive_iterate hf k) x (f^[r] x)
      rw [← Function.iterate_add_apply, hmk] at hnc
      exact hnc.trans_lt hkx
    refine ⟨f^[r] x, ?_, ⟨f^[r - 1] x, ?_⟩⟩
    · rw [Metric.mem_ball, dist_comm]
      exact hrx
    · rw [← Function.iterate_succ_apply' f (r - 1), Nat.succ_eq_add_one,
        Nat.sub_add_cancel hr_pos]
  have hclosed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hisom.continuous).isClosed
  have hsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
  exact ⟨⟨hisom.injective, hsurj⟩, hisom⟩

/-- Every surjective nonexpansive self-map of a compact metric space is a bijective isometry. -/
theorem bijective_isometry_of_surjective_nonexpansive_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hsurj : Function.Surjective f) (hf : IsNonexpansive f) :
    Function.Bijective f ∧ Isometry f :=
  PaperLib.Metric.bijective_isometry_of_surjective_nonexpansive_of_totallyBounded
    isCompact_univ.totallyBounded hsurj ((isNonexpansive_iff f).mp hf)

end CompactMetric

/-! ### Finite-Dimensional Wigner Characterizations (Corollary 1.2) -/

section FiniteDimensionalWigner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- In finite dimensions, every noncontractive self-map of `PureState H` is a Wigner symmetry. -/
theorem isWignerSymmetry_of_noncontractive_of_finiteDimensional
    {φ : PureState H → PureState H} (hφ : IsNoncontractive φ) : IsWignerSymmetry φ := by
  have : CompactSpace (PureState H) := compactSpace_isRankOneProjection H
  obtain ⟨hbij, hisom⟩ := surjective_isometry_of_noncontractive_of_compactSpace hφ
  exact isWignerSymmetry_of_surjective_isometry φ hisom hbij.surjective

/-- In finite dimensions, every surjective nonexpansive self-map of `PureState H` is a Wigner
symmetry. -/
theorem isWignerSymmetry_of_surjective_nonexpansive_of_finiteDimensional
    {φ : PureState H → PureState H} (hsurj : Function.Surjective φ) (hφ : IsNonexpansive φ) :
    IsWignerSymmetry φ := by
  have : CompactSpace (PureState H) := compactSpace_isRankOneProjection H
  obtain ⟨hbij, hisom⟩ :=
    bijective_isometry_of_surjective_nonexpansive_of_compactSpace hsurj hφ
  exact isWignerSymmetry_of_surjective_isometry φ hisom hbij.surjective

/-- In finite dimensions, every injective nonexpansive self-map of `PureState H` is a Wigner
symmetry. -/
theorem isWignerSymmetry_of_injective_nonexpansive_of_finiteDimensional
    {φ : PureState H → PureState H} (hinj : Function.Injective φ) (hφ : IsNonexpansive φ) :
    IsWignerSymmetry φ := by
  by_cases hnt : Nontrivial H
  · have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let e : PureState H ≃ₜ TauCeti.ComplexProjectiveSpace d :=
      rankOneProjectionHomeomorphComplexProjectiveSpace H hd
    let ψ : TauCeti.ComplexProjectiveSpace d → TauCeti.ComplexProjectiveSpace d :=
      e ∘ φ ∘ e.symm
    have hψ_cont : Continuous ψ := e.continuous.comp (hφ.continuous.comp e.symm.continuous)
    have hψ_inj : Function.Injective ψ := e.injective.comp (hinj.comp e.symm.injective)
    have hψ_surj : Function.Surjective ψ :=
      Continuous.surjective_of_injective (E := Fin d → ℂ) (F := Fin d → ℂ) hψ_cont hψ_inj rfl
    have hsurj : Function.Surjective φ := fun Q ↦ by
      obtain ⟨p, hp⟩ := hψ_surj (e Q)
      refine ⟨e.symm p, e.injective ?_⟩
      simpa [ψ] using hp
    exact isWignerSymmetry_of_surjective_nonexpansive_of_finiteDimensional hsurj hφ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine (isWignerSymmetry_iff φ).mpr (Or.inl ⟨LinearIsometryEquiv.refl ℂ H, fun P ↦ ?_⟩)
    rcases exists_pureStateVec P with ⟨v, hv, _⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero] at hv
    exact False.elim (zero_ne_one hv)

end FiniteDimensionalWigner

/-! ### Lemma 2.2 and COSP / Orthonormal Basis Equivalences -/

section LemmaTwoTwoAndCOSP

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For unit vectors `v, w : H`, `tr (P_v P_w) = ‖⟪v, w⟫_ℂ‖ ^ 2`. -/
theorem operatorTrace_pureStateVec_mul_pureStateVec [CompleteSpace H] {v w : H}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ((pureStateVec v hv : H →L[ℂ] H) * (pureStateVec w hw : H →L[ℂ] H)).operatorTrace =
      ((‖⟪v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [coe_pureStateVec, coe_pureStateVec, operatorTrace_rankOne_mul_rankOne]
  rfl

/-- For unit vectors `v, w : H`, `dist (P_v, P_w) = √(1 - ‖⟪v, w⟫_ℂ‖ ^ 2)`. -/
theorem dist_pureStateVec_eq_sqrt {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    dist (pureStateVec v hv) (pureStateVec w hw) = √(1 - ‖⟪v, w⟫_ℂ‖ ^ 2) :=
  dist_pureStateVec hv hw

/-- A family of rank-one projections `P_{v_i}` attached to unit vectors `v : ι → H` is a COSP
if and only if `v` is the underlying family of a Hilbert basis `b : HilbertBasis ι ℂ H`. -/
theorem exists_hilbertBasis_of_isCOSP [CompleteSpace H] {v : ι → H} (hv : ∀ i, ‖v i‖ = 1) :
    IsCOSP (fun i ↦ pureStateVec (v i) (hv i)) ↔
      ∃ b : HilbertBasis ι ℂ H, ∀ i, b i = v i := by
  constructor
  · intro hcosp
    exact ⟨hilbertBasisOfIsCOSP hv hcosp, fun i ↦ congrFun (coe_hilbertBasisOfIsCOSP hv hcosp) i⟩
  · rintro ⟨b, hb⟩
    have hfun : (fun i ↦ pureStateVec (v i) (hv i)) =
        (fun i ↦ pureStateVec (b i) (b.orthonormal.1 i)) := by
      funext i
      exact Subtype.ext (by simp [hb i])
    rw [hfun]
    exact isCOSP_hilbertBasis b

/-- In a finite-dimensional complex inner product space, every OSP has finite index type of
cardinality at most `Module.finrank ℂ H`. -/
theorem finite_and_card_le_of_isOSP_of_finiteDimensional [FiniteDimensional ℂ H]
    {P : ι → PureState H} (hP : IsOSP P) :
    Finite ι ∧ Nat.card ι ≤ Module.finrank ℂ H := by
  choose v hv hPv using fun i ↦ exists_pureStateVec (P i)
  have hP_eq : P = fun i ↦ pureStateVec (v i) (hv i) := funext hPv
  rw [hP_eq, isOSP_pureStateVec_iff] at hP
  have hlin : LinearIndependent ℂ v := hP.linearIndependent
  have hfin : Finite ι := hlin.finite
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hlin.fintype_card_le_finrank

/-- In a finite-dimensional complex inner product space, every COSP has finite index type of
cardinality equal to `Module.finrank ℂ H`. -/
theorem finite_and_card_eq_of_isCOSP_of_finiteDimensional [FiniteDimensional ℂ H]
    {P : ι → PureState H} (hP : IsCOSP P) :
    Finite ι ∧ Nat.card ι = Module.finrank ℂ H := by
  choose v hv hPv using fun i ↦ exists_pureStateVec (P i)
  have hP_eq : P = fun i ↦ pureStateVec (v i) (hv i) := funext hPv
  rw [hP_eq, isCOSP_pureStateVec_iff] at hP
  rcases hP with ⟨horth, hbot⟩
  have hlin : LinearIndependent ℂ v := horth.linearIndependent
  have hfin : Finite ι := hlin.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    have _ : IsClosed ((Submodule.span ℂ (Set.range v) : Submodule ℂ H) : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    have hbb := Submodule.orthogonal_orthogonal (Submodule.span ℂ (Set.range v))
    rw [hbot, Submodule.bot_orthogonal_eq_top] at hbb
    exact hbb.symm
  let b : Module.Basis ι ℂ H := Module.Basis.mk hlin (le_of_eq hspan.symm)
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card, Module.finrank_eq_card_basis b]

/-- In a finite-dimensional complex inner product space, an OSP indexed by a `Fintype` of
cardinality `Module.finrank ℂ H` is necessarily a COSP. -/
theorem isCOSP_of_isOSP_of_card_eq_finrank [FiniteDimensional ℂ H] [Fintype ι]
    (hcard : Fintype.card ι = Module.finrank ℂ H) {P : ι → PureState H} (hP : IsOSP P) :
    IsCOSP P := by
  classical
  rw [isCOSP_iff]
  refine ⟨hP, fun R hR ↦ ?_⟩
  choose v hv hPv using fun i ↦ exists_pureStateVec (P i)
  rcases exists_pureStateVec R with ⟨w, hw, hRw⟩
  have hP_eq : P = fun i ↦ pureStateVec (v i) (hv i) := funext hPv
  have horth : Orthonormal ℂ v := (isOSP_pureStateVec_iff hv).mp (hP_eq ▸ hP)
  let u : Option ι → H := Option.elim' w v
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp [u, hw]
    · have hi := hR j
      rw [hRw, hPv j, isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hw (hv j)] at hi
      simp [u, hi]
    · have hi := hR i
      rw [hRw, hPv i, isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hw (hv i)] at hi
      simp [u, inner_eq_zero_symm.mp hi]
    · by_cases hij : i = j
      · subst hij
        simp [u, hv i]
      · simp [u, hij, horth.2 hij]
  have hle : Fintype.card (Option ι) ≤ Module.finrank ℂ H :=
    hu_orth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_option, hcard] at hle
  omega

end LemmaTwoTwoAndCOSP

/-! ### Lemma 2.3 and Corollary 2.4 -/

section LemmaTwoThreeAndCorollaryTwoFour

private lemma isStarProjection_sum_of_isOSP {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : ι → PureState H} (hP : IsOSP P)
    (s : Finset ι) :
    IsStarProjection (∑ i ∈ s, (P i : H →L[ℂ] H)) := by
  classical
  have hP' : Pairwise fun i j ↦ IsOrthogonal (P i) (P j) := (isOSP_iff P).mp hP
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨by simp [IsIdempotentElem], by simp⟩
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      refine (P a).2.isStarProjection.add ih ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : a ≠ j := fun h ↦ has (h ▸ hj)
      exact (isOrthogonal_iff (P a) (P j)).mp (hP' hne)

/-- The preimage of an OSP under a nonexpansive map `PureState H → PureState K` is again an
OSP. -/
theorem isOSP_preimage_of_isNonexpansive {H K ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {φ : PureState H → PureState K} (hφ : IsNonexpansive φ) {P : ι → PureState K}
    (hP : IsOSP P) {Q : ι → PureState H} (hQP : ∀ i, φ (Q i) = P i) : IsOSP Q := by
  rw [isOSP_iff]
  intro i j hij
  rw [isOrthogonal_iff_norm_sub_eq_one]
  refine le_antisymm ((Q i).2.norm_sub_le_one (Q j).2) ?_
  have h1 : ‖(P i : K →L[ℂ] K) - (P j : K →L[ℂ] K)‖ = 1 :=
    (isOrthogonal_iff_norm_sub_eq_one (P i) (P j)).mp ((isOSP_iff P).mp hP hij)
  have hle := (isNonexpansive_iff φ).mp hφ (Q i) (Q j)
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hQP i, hQP j, h1] at hle
  exact hle

/-- If `φ : PureState H → PureState K` is nonexpansive and maps `Q i` onto an OSP `P i`, then
Loewner domination `R ≤ ∑ i, Q i` implies `φ R ≤ ∑ i, P i`. -/
theorem le_sum_of_isNonexpansive_of_le_sum {H K ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Fintype ι] {φ : PureState H → PureState K} (hφ : IsNonexpansive φ)
    {P : ι → PureState K} (hP : IsOSP P) {Q : ι → PureState H} (hQP : ∀ i, φ (Q i) = P i)
    {R : PureState H} (hR : (R : H →L[ℂ] H) ≤ ∑ i : ι, (Q i : H →L[ℂ] H)) :
    (φ R : K →L[ℂ] K) ≤ ∑ i : ι, (P i : K →L[ℂ] K) := by
  have hQ : IsOSP Q := isOSP_preimage_of_isNonexpansive hφ hP hQP
  let SQ : H →L[ℂ] H := ∑ i : ι, (Q i : H →L[ℂ] H)
  let SP : K →L[ℂ] K := ∑ i : ι, (P i : K →L[ℂ] K)
  have hSQ : IsStarProjection SQ := isStarProjection_sum_of_isOSP hQ Finset.univ
  have hSP : IsStarProjection SP := isStarProjection_sum_of_isOSP hP Finset.univ
  choose q hq hQq using fun i ↦ exists_pureStateVec (Q i)
  choose e he hPe using fun i ↦ exists_pureStateVec (P i)
  rcases exists_pureStateVec R with ⟨w, hw, hRw⟩
  rcases exists_pureStateVec (φ R) with ⟨u, hu, hφRu⟩
  have he_orth : Orthonormal ℂ e := by
    rw [← isOSP_pureStateVec_iff he]
    simpa [funext hPe] using hP
  have hmulQ : SQ * (R : H →L[ℂ] H) = (R : H →L[ℂ] H) :=
    (IsStarProjection.le_iff_mul_eq_right hSQ R.2.isStarProjection).mp hR
  have hSQw : SQ w = w := by
    have h1 := congrArg (fun T : H →L[ℂ] H ↦ T w) hmulQ
    have hRw_self : (R : H →L[ℂ] H) w = w := by
      rw [hRw, coe_pureStateVec, rankOne_apply, inner_self_eq_norm_sq_to_K, hw]
      simp
    simpa [mul_apply_eq_comp, comp_apply, hRw_self] using h1
  have hsum_q : (∑ i : ι, ‖⟪q i, w⟫_ℂ‖ ^ 2) = 1 := by
    have hinner : ⟪w, SQ w⟫_ℂ = 1 := by
      rw [hSQw, inner_self_eq_norm_sq_to_K, hw]
      simp
    have hsum_apply : SQ w = ∑ i : ι, ⟪q i, w⟫_ℂ • q i := by
      simp only [SQ, sum_apply, hQq, coe_pureStateVec, rankOne_apply]
    rw [hsum_apply, inner_sum] at hinner
    have hre := congrArg Complex.reCLM hinner
    rw [map_sum] at hre
    simp only [Complex.reCLM_apply, Complex.one_re] at hre
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hre
    rw [inner_smul_right, ← inner_conj_symm (q i) w, RCLike.conj_mul, Complex.norm_conj,
      norm_inner_symm]
    norm_cast
  have hle_terms : ∀ i : ι, ‖⟪q i, w⟫_ℂ‖ ^ 2 ≤ ‖⟪e i, u⟫_ℂ‖ ^ 2 := fun i ↦ by
    have htr := (isNonexpansive_pureState_iff_re_trace φ).mp hφ (Q i) R
    rw [hQP i, hQq i, hPe i, hφRu, hRw, coe_pureStateVec, coe_pureStateVec, coe_pureStateVec,
      coe_pureStateVec, operatorTrace_rankOne_mul_rankOne, operatorTrace_rankOne_mul_rankOne]
      at htr
    norm_cast at htr
  have hsum_e_ge : 1 ≤ ∑ i : ι, ‖⟪e i, u⟫_ℂ‖ ^ 2 := by
    rw [← hsum_q]
    exact Finset.sum_le_sum fun i _ ↦ hle_terms i
  let z : K := ∑ i : ι, ⟪e i, u⟫_ℂ • e i
  have horth_uz : ∀ i : ι, ⟪e i, u - z⟫_ℂ = 0 := fun i ↦ by
    rw [inner_sub_right, inner_sum]
    have hzi : (∑ j : ι, ⟪e i, ⟪e j, u⟫_ℂ • e j⟫_ℂ) = ⟪e i, u⟫_ℂ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he i]
        simp
      · intro j _ hji
        rw [inner_smul_right, he_orth.2 hji.symm, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hzi, sub_self]
  have hinner_z_uz : ⟪z, u - z⟫_ℂ = 0 := by
    simp only [z, sum_inner, inner_smul_left]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [horth_uz i, mul_zero]
  have hu_sq : ‖u‖ ^ 2 = ‖z‖ ^ 2 + ‖u - z‖ ^ 2 := by
    have hu_eq : u = z + (u - z) := by abel
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (u - z) hinner_z_uz
    rw [← hu_eq] at h
    linarith [sq ‖u‖, sq ‖z‖, sq ‖u - z‖]
  have hz_sq : ‖z‖ ^ 2 = ∑ i : ι, ‖⟪e i, u⟫_ℂ‖ ^ 2 := by
    have hiz : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hzz : ⟪z, z⟫_ℂ = ∑ i : ι, ((‖⟪e i, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [z]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, sum_inner, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, he i]
        norm_num
        rw [← inner_conj_symm (e i) u, RCLike.conj_mul]
        simp [norm_inner_symm]
      · intro j _ hji
        rw [inner_smul_left, he_orth.2 hji, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hzz, ← Complex.ofReal_sum] at hiz
    exact Complex.ofReal_injective hiz
  have huz0 : u = z := by
    rw [hu, one_pow, hz_sq] at hu_sq
    have hnorm0 : ‖u - z‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u - z‖]
    have h0 : ‖u - z‖ = 0 := by nlinarith [norm_nonneg (u - z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hSPu : SP u = u := by
    have hsum_apply : SP u = z := by
      simp only [SP, z, sum_apply, hPe, coe_pureStateVec, rankOne_apply]
    rw [hsum_apply, ← huz0]
  have hmulP : SP * (φ R : K →L[ℂ] K) = (φ R : K →L[ℂ] K) := by
    ext x
    change SP ((φ R : K →L[ℂ] K) x) = (φ R : K →L[ℂ] K) x
    rw [hφRu, coe_pureStateVec, rankOne_apply, map_smul, hSPu]
  exact (IsStarProjection.le_iff_mul_eq_right hSP (φ R).2.isStarProjection).mpr hmulP

/-- Finite-subset domination form: if `φ : PureState H → PureState K` is nonexpansive and maps
`Q i` onto `P i` for `i ∈ s` where `{P i | i ∈ s}` is an OSP, then Loewner domination
`R ≤ ∑ i ∈ s, Q i` implies `φ R ≤ ∑ i ∈ s, P i`. -/
theorem le_sum_finset_of_isNonexpansive_of_le_sum {H K ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {φ : PureState H → PureState K} (hφ : IsNonexpansive φ) {s : Finset ι}
    {P : ι → PureState K} (hP : (↑s : Set ι).Pairwise fun i j ↦ IsOrthogonal (P i) (P j))
    {Q : ι → PureState H} (hQP : ∀ i ∈ s, φ (Q i) = P i) {R : PureState H}
    (hR : (R : H →L[ℂ] H) ≤ ∑ i ∈ s, (Q i : H →L[ℂ] H)) :
    (φ R : K →L[ℂ] K) ≤ ∑ i ∈ s, (P i : K →L[ℂ] K) := by
  have hPs : IsOSP (fun i : s ↦ P i.1) :=
    (isOSP_iff _).mpr fun a b hab ↦ hP a.2 b.2 (fun h ↦ hab (Subtype.ext h))
  rw [← Finset.sum_coe_sort s fun i ↦ (Q i : H →L[ℂ] H)] at hR
  rw [← Finset.sum_coe_sort s fun i ↦ (P i : K →L[ℂ] K)]
  exact le_sum_of_isNonexpansive_of_le_sum hφ hPs (fun i ↦ hQP i.1 i.2) hR

/-- Set-level range equivalence: for a nonexpansive map `φ : PureState H → PureState H`, `φ` maps
some OSP set onto a COSP set if and only if some COSP set is contained in `Set.range φ`. -/
theorem exists_isOSPSet_isCOSPSet_image_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) :
    (∃ S : Set (PureState H), IsOSPSet S ∧ IsCOSPSet (φ '' S)) ↔
      (∃ T : Set (PureState H), IsCOSPSet T ∧ T ⊆ Set.range φ) := by
  constructor
  · rintro ⟨S, _, hC⟩
    exact ⟨φ '' S, hC, Set.image_subset_range _ _⟩
  · rintro ⟨T, hT, hT_sub⟩
    rw [isCOSPSet_iff, isOSPSet_iff] at hT
    choose q hq using fun t : T ↦ hT_sub t.2
    let P : T → PureState H := Subtype.val
    have hP : IsOSP P := (isOSP_iff P).mpr fun t₁ t₂ hne ↦
      hT.1 t₁.2 t₂.2 (fun h ↦ hne (Subtype.ext h))
    have hQ : IsOSP q := isOSP_preimage_of_isNonexpansive hφ hP hq
    refine ⟨Set.range q, hQ.isOSPSet_range, ?_⟩
    have himg : φ '' Set.range q = T := by
      ext y
      constructor
      · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
        rw [hq t]
        exact t.2
      · intro hy
        refine ⟨q ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hq ⟨y, hy⟩⟩
    rw [himg, isCOSPSet_iff, isOSPSet_iff]
    exact hT

/-- Indexed-family lifting: if `φ` is nonexpansive and `P : ι → PureState H` is a COSP
contained in `Set.range φ`, then there exists an OSP `Q : ι → PureState H` with `φ ∘ Q = P`. -/
theorem exists_isOSP_isCOSP_comp_of_isCOSP {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {P : ι → PureState H} (hP : IsCOSP P) (hP_sub : Set.range P ⊆ Set.range φ) :
    ∃ Q : ι → PureState H, IsOSP Q ∧ φ ∘ Q = P := by
  choose Q hQ using fun i ↦ hP_sub ⟨i, rfl⟩
  exact ⟨Q, isOSP_preimage_of_isNonexpansive hφ ((isCOSP_iff P).mp hP).1 hQ, funext hQ⟩

/-- Indexed-family range equivalence in general dimension: a nonexpansive map
`φ : PureState H → PureState H` maps some OSP onto a COSP if and only if some COSP is contained
in `Set.range φ`. -/
theorem exists_isOSP_isCOSP_comp_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) :
    (∃ (κ : Type u) (Q : κ → PureState H), IsOSP Q ∧ IsCOSP (φ ∘ Q)) ↔
      (∃ (ι : Type u) (P : ι → PureState H), IsCOSP P ∧ Set.range P ⊆ Set.range φ) := by
  constructor
  · rintro ⟨κ, Q, _, hC⟩
    exact ⟨κ, φ ∘ Q, hC, Set.range_comp_subset_range Q φ⟩
  · rintro ⟨ι, P, hP, hP_sub⟩
    obtain ⟨Q, hQ, hcomp⟩ := exists_isOSP_isCOSP_comp_of_isCOSP hφ hP hP_sub
    exact ⟨ι, Q, hQ, hcomp.symm ▸ hP⟩

/-- In finite dimensions, if an OSP `S` is mapped onto a COSP `φ '' S`, then `S` itself is a
COSP. -/
theorem isCOSPSet_of_isOSPSet_of_isCOSPSet_image_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {φ : PureState H → PureState H} {S : Set (PureState H)}
    (hS : IsOSPSet S) (himg : IsCOSPSet (φ '' S)) : IsCOSPSet S := by
  have hS' : S.Pairwise IsOrthogonal := (isOSPSet_iff S).mp hS
  have himg' := (isCOSPSet_iff (φ '' S)).mp himg
  let QS : S → PureState H := Subtype.val
  let PT : ↥(φ '' S) → PureState H := Subtype.val
  have hQS : IsOSP QS := (isOSP_iff QS).mpr fun x y hne ↦
    hS' x.2 y.2 (fun h ↦ hne (Subtype.ext h))
  have hPT : IsCOSP PT := (isCOSP_iff PT).mpr
    ⟨(isOSP_iff PT).mpr fun x y hne ↦
        ((isOSPSet_iff (φ '' S)).mp himg'.1) x.2 y.2 (fun h ↦ hne (Subtype.ext h)),
      fun R hR ↦ himg'.2 R fun P hP ↦ hR ⟨P, hP⟩⟩
  obtain ⟨_, hleS⟩ := finite_and_card_le_of_isOSP_of_finiteDimensional hQS
  obtain ⟨_, heqT⟩ := finite_and_card_eq_of_isCOSP_of_finiteDimensional hPT
  have : Fintype S := Fintype.ofFinite S
  have : Fintype ↥(φ '' S) := Fintype.ofFinite ↥(φ '' S)
  let f : S → ↥(φ '' S) := fun x ↦ ⟨φ x.1, Set.mem_image_of_mem φ x.2⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcard_le : Fintype.card ↥(φ '' S) ≤ Fintype.card S :=
    Fintype.card_le_of_surjective f hf_surj
  rw [Nat.card_eq_fintype_card] at hleS heqT
  have hcardS : Fintype.card S = Module.finrank ℂ H := by omega
  have hcospQS := (isCOSP_iff QS).mp (isCOSP_of_isOSP_of_card_eq_finrank hcardS hQS)
  exact (isCOSPSet_iff S).mpr ⟨hS, fun R hR ↦ hcospQS.2 R fun x ↦ hR x.1 x.2⟩

/-- In finite dimensions, if an OSP `Q` satisfies `IsCOSP (φ ∘ Q)`, then `Q` itself is a COSP. -/
theorem isCOSP_of_isOSP_of_isCOSP_comp_of_finiteDimensional {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {φ : PureState H → PureState H}
    {Q : κ → PureState H} (hQ : IsOSP Q) (hφQ : IsCOSP (φ ∘ Q)) : IsCOSP Q := by
  obtain ⟨_, hcard⟩ := finite_and_card_eq_of_isCOSP_of_finiteDimensional hφQ
  have : Fintype κ := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card] at hcard
  exact isCOSP_of_isOSP_of_card_eq_finrank hcard hQ

/-- Set-level finite-dimensional range equivalence: in finite dimensions, a nonexpansive map `φ`
maps some COSP set onto a COSP set if and only if some COSP set is contained in `Set.range φ`. -/
theorem exists_isCOSPSet_isCOSPSet_image_iff_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) :
    (∃ S : Set (PureState H), IsCOSPSet S ∧ IsCOSPSet (φ '' S)) ↔
      (∃ T : Set (PureState H), IsCOSPSet T ∧ T ⊆ Set.range φ) := by
  rw [← exists_isOSPSet_isCOSPSet_image_iff hφ]
  constructor
  · rintro ⟨S, hS, himg⟩
    exact ⟨S, ((isCOSPSet_iff S).mp hS).1, himg⟩
  · rintro ⟨S, hS, himg⟩
    exact ⟨S, isCOSPSet_of_isOSPSet_of_isCOSPSet_image_of_finiteDimensional hS himg, himg⟩

/-- Indexed-family finite-dimensional range equivalence: in finite dimensions, a nonexpansive
map `φ` maps some COSP onto a COSP if and only if some COSP is contained in `Set.range φ`. -/
theorem exists_isCOSP_isCOSP_comp_iff_of_finiteDimensional {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {φ : PureState H → PureState H}
    (hφ : IsNonexpansive φ) :
    (∃ (κ : Type u) (Q : κ → PureState H), IsCOSP Q ∧ IsCOSP (φ ∘ Q)) ↔
      (∃ (ι : Type u) (P : ι → PureState H), IsCOSP P ∧ Set.range P ⊆ Set.range φ) := by
  rw [← exists_isOSP_isCOSP_comp_iff hφ]
  constructor
  · rintro ⟨κ, Q, hQ, hφQ⟩
    exact ⟨κ, Q, ((isCOSP_iff Q).mp hQ).1, hφQ⟩
  · rintro ⟨κ, Q, hQ, hφQ⟩
    exact ⟨κ, Q, isCOSP_of_isOSP_of_isCOSP_comp_of_finiteDimensional hQ hφQ, hφQ⟩

end LemmaTwoThreeAndCorollaryTwoFour

end Papers.arxiv_2305_05123
