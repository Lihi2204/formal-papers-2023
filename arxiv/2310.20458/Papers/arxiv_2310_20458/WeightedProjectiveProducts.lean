module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Toric.SimplicialCone
public import Papers.arxiv_2310_20458.Defs
public import Papers.arxiv_2310_20458.FanAndTerminality
public import Papers.arxiv_2310_20458.KernelLattice
public import Papers.arxiv_2310_20458.TerminalityCriterion
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm-to-Fan Bridge, Weighted Projective Spaces, and Products

Connects `testTerminality` to `IsTerminalFan`, formalizes weighted projective spaces and Kasprzyk's
criterion, proves block-diagonal weight matrices realize `TauCeti.Toric.Fan.prod` and are terminal
iff both factors are terminal, and verifies concrete examples.

## Main declarations
- `testTerminality_eq_true_iff_isTerminalFan`, `not_isTerminalFan_W_err2`, `isTerminalFan_W_p2p2`
- `wpsSum`, `IsWellFormedWPS`, `IsWPSKernelBasis`, `wpsFan`, `isTerminalWPSPolytope_iff_kasprzyk`
- `blockDiagWeight`, `galeDualFan_blockDiagWeight_equiv_prod`, `isTerminalFan_blockDiagWeight_iff`
- `coneMultiplicity_wps112_chart_two`, `not_isRegular_wpsFan_112`, `isTerminalWPSPolytope_1112`

## Source correspondence
`main.tex` (`arXiv:2310.20458v1`): Section 5 (Algorithm 1, lines
317–333), Appendix A (lines 459–504, 573), and Appendix B (lines 610–626).

## Formalization Notes
None in Appendix A/B (`not_isTerminalFan_W_err2` links Entry 2 of `README.md#formalization-notes` to
`IsTerminalFan`).
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

/-! ### 1. Headline bridge: Algorithm 1 ↔ fan terminality -/

section AlgorithmFanBridge
variable {N : ℕ}

/-- Equivalence between the computable terminality decision procedure and Reid's terminality
criterion on the Gale dual toric fan. -/
theorem testTerminality_eq_true_iff_isTerminalFan {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    testTerminality W = true ↔ IsTerminalFan (galeDualFan hW hM) :=
  (testTerminality_eq_true_iff_isMostlyEmptyPolytope hW hM).trans
    (isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope hW hM).symm

/-- The weight matrix `W_err2` produces a non-terminal Gale dual toric fan. -/
theorem not_isTerminalFan_W_err2 :
    ¬ IsTerminalFan (galeDualFan isAdmissibleWeight_W_err2 isKernelBasis_W_err2_M_err2) :=
  (isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope ..).not.mpr not_isMostlyEmptyPolytope_M_err2

/-- The smooth Picard-rank-two toric Fano fourfold `ℙ² × ℙ²` has a terminal Gale dual fan. -/
theorem isTerminalFan_W_p2p2 :
    IsTerminalFan (galeDualFan isAdmissibleWeight_W_p2p2 isKernelBasis_W_p2p2_M_p2p2) :=
  (isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope ..).mpr isMostlyEmptyPolytope_M_p2p2

end AlgorithmFanBridge

/-! ### 2. Weighted projective spaces `ℙ(a₁, ..., a_N)` and Kasprzyk's criterion -/

section WeightedProjectiveSpace
variable {N : ℕ}

private theorem mem_convexHull_range_iff {α V : Type*} [Fintype α] [AddCommGroup V] [Module ℝ V]
    (f : α → V) (x : V) :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : α → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : α, w j = 1) ∧ ∑ j : α, w j • f j = x := by
  classical
  let S : Set V := {y | ∃ w : α → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : α, w j = 1) ∧ ∑ j : α, w j • f j = y}
  refine ⟨fun hx ↦ convexHull_min (t := S)
    (by rintro _ ⟨j₀, rfl⟩
        exact ⟨fun j ↦ if j = j₀ then 1 else 0, fun j ↦ by dsimp; split_ifs <;> norm_num,
          by simp, by simp⟩)
    (by rintro _ ⟨w₁, h1, s1, rfl⟩ _ ⟨w₂, h2, s2, rfl⟩ u v hu hv huv
        exact ⟨fun j ↦ u * w₁ j + v * w₂ j,
          fun j ↦ add_nonneg (mul_nonneg hu (h1 j)) (mul_nonneg hv (h2 j)),
          by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, mul_one, huv],
          by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩) hx,
    fun ⟨w, hw0, hw1, hx⟩ ↦ hx ▸ (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw0 j) hw1 fun j _ ↦
      subset_convexHull ℝ _ ⟨j, rfl⟩⟩

private theorem erase_univ_ne_univ (k : Fin N) : Finset.univ.erase k ≠ Finset.univ := fun h ↦
  Finset.notMem_erase k Finset.univ (h.symm ▸ Finset.mem_univ k)

private theorem exists_notMem_of_ne_univ {I : Finset (Fin N)} (hI : I ≠ Finset.univ) :
    ∃ k : Fin N, k ∉ I := by
  by_contra h; push Not at h; exact hI (Finset.eq_univ_iff_forall.mpr h)

/-- The sum `a = a₁ + ... + a_N` of weights of a weighted projective space `ℙ(a₁, ..., a_N)`. -/
def wpsSum (a : Fin N → ℕ) : ℕ := ∑ i : Fin N, a i
theorem wpsSum_def (a : Fin N → ℕ) : wpsSum a = ∑ i : Fin N, a i := by rfl

/-- A tuple `a : Fin N → ℕ` defines a *well-formed* weighted projective space `ℙ(a₁, ..., a_N)` if
`2 ≤ N`, every `a_i > 0`, and deleting any weight leaves gcd `1`. -/
def IsWellFormedWPS (a : Fin N → ℕ) : Prop :=
  2 ≤ N ∧ (∀ i : Fin N, 0 < a i) ∧ ∀ k : Fin N, (Finset.univ.erase k).gcd a = 1
theorem isWellFormedWPS_iff (a : Fin N → ℕ) :
    IsWellFormedWPS a ↔
      2 ≤ N ∧ (∀ i : Fin N, 0 < a i) ∧ ∀ k : Fin N, (Finset.univ.erase k).gcd a = 1 := by rfl

/-- The weight linear form `x ↦ ∑ i, a_i * x_i` on `ℤ^N`. -/
def wpsRowLin (a : Fin N → ℕ) : (Fin N → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i : Fin N, (a i : ℤ) * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem wpsRowLin_apply (a : Fin N → ℕ) (x : Fin N → ℤ) :
    wpsRowLin a x = ∑ i : Fin N, (a i : ℤ) * x i := by rfl

/-- An `N × (N - 1)` integer matrix `K` is a *WPS kernel basis* for `a : Fin N → ℕ` if
`K.mulVecLin` is injective with range `ker (wpsRowLin a)`. -/
structure IsWPSKernelBasis (a : Fin N → ℕ) (K : Matrix (Fin N) (Fin (N - 1)) ℤ) : Prop where
  /-- Columns of `K` are linearly independent over `ℤ`. -/
  injective : Function.Injective K.mulVecLin
  /-- Columns of `K` span `ker (wpsRowLin a)` over `ℤ`. -/
  range_eq_ker : LinearMap.range K.mulVecLin = LinearMap.ker (wpsRowLin a)

theorem isWPSKernelBasis_iff (a : Fin N → ℕ) (K : Matrix (Fin N) (Fin (N - 1)) ℤ) :
    IsWPSKernelBasis a K ↔
      Function.Injective K.mulVecLin ∧ LinearMap.range K.mulVecLin = LinearMap.ker (wpsRowLin a) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The real ray vector `e_j ∈ ℝ^{N-1}` corresponding to row `j` of a WPS kernel basis `K`. -/
def wpsRayVec (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (j : Fin N) : Fin (N - 1) → ℝ :=
  intCastMap (N - 1) (K j)
@[simp] theorem wpsRayVec_apply (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (j : Fin N) (c : Fin (N - 1)) :
    wpsRayVec K j c = (K j c : ℝ) := intCastMap_apply (N - 1) (K j) c
private theorem wpsRayVec_eq_cast (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (j : Fin N) :
    wpsRayVec K j = fun c ↦ (K j c : ℝ) := by ext c; exact wpsRayVec_apply K j c

/-- The fan polytope `conv{e₁, ..., e_N} ⊂ ℝ^{N-1}` of a weighted projective space. -/
def wpsPolytope (K : Matrix (Fin N) (Fin (N - 1)) ℤ) : Set (Fin (N - 1) → ℝ) :=
  convexHull ℝ (Set.range (wpsRayVec K))
theorem wpsPolytope_def (K : Matrix (Fin N) (Fin (N - 1)) ℤ) :
    wpsPolytope K = convexHull ℝ (Set.range (wpsRayVec K)) := by rfl

/-- A WPS polytope is *terminal* (mostly empty) iff its only lattice points are `0` and vertices. -/
def IsTerminalWPSPolytope (K : Matrix (Fin N) (Fin (N - 1)) ℤ) : Prop :=
  IsMostlyEmpty (wpsPolytope K) (Set.range (wpsRayVec K))
theorem isTerminalWPSPolytope_iff (K : Matrix (Fin N) (Fin (N - 1)) ℤ) :
    IsTerminalWPSPolytope K ↔
      ∀ z : Fin (N - 1) → ℤ, intCastMap (N - 1) z ∈ wpsPolytope K →
        z = 0 ∨ ∃ j : Fin N, z = K j := by
  have hinj := (isIntegralLattice_intCastMap (N - 1)).injective
  rw [IsTerminalWPSPolytope, isMostlyEmpty_iff]
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (hinj (by simpa using h0)))
        (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, hinj hj.symm⟩),
     fun h ↦ h.elim (fun h0 ↦ Or.inl (h0 ▸ map_zero _)) (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, hj ▸ rfl⟩)⟩

/-- The pointed cone `Cone{e_j | j ∈ I} ⊆ ℝ^{N-1}` of a weighted projective space fan. -/
def wpsCone (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (I : Finset (Fin N)) :
    PointedCone ℝ (Fin (N - 1) → ℝ) :=
  PointedCone.hull ℝ (wpsRayVec K '' (I : Set (Fin N)))
theorem wpsCone_def (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (I : Finset (Fin N)) :
    wpsCone K I = PointedCone.hull ℝ (wpsRayVec K '' (I : Set (Fin N))) := by rfl

theorem mem_wpsCone_iff (K : Matrix (Fin N) (Fin (N - 1)) ℤ) (I : Finset (Fin N))
    (x : Fin (N - 1) → ℝ) :
    x ∈ wpsCone K I ↔
      ∃ c : Fin N → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, j ∉ I → c j = 0) ∧
        ∑ j ∈ I, c j • wpsRayVec K j = x := by
  classical
  rw [wpsCone_def, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, hcI, hc0, rfl⟩
    rw [Finsupp.mem_supported] at hcI
    refine ⟨fun j ↦ c j, hc0, fun j hj ↦ by_contra fun hne ↦
      hj (hcI (Finsupp.mem_support_iff.mpr hne)), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact (Finset.sum_subset (Finset.coe_subset.mp hcI) fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]).symm
  · rintro ⟨c, hc0, hcsupp, rfl⟩
    have hsupp : (Finsupp.equivFunOnFinite.symm c).support ⊆ I := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj; exact by_contra fun hnot ↦ hj (hcsupp j hnot)
    refine ⟨Finsupp.equivFunOnFinite.symm c, (Finsupp.mem_supported _ _).mpr hsupp, hc0, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset hsupp fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]

private theorem wpsCone_eq_hull_range_sub (K : Matrix (Fin N) (Fin (N - 1)) ℤ)
    (I : Finset (Fin N)) :
    wpsCone K I = PointedCone.hull ℝ (Set.range fun r : I ↦ wpsRayVec K r.1) := by
  rw [wpsCone_def]; congr 1; ext x; simp

private theorem finset_nat_gcd_eq_one_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    s.gcd f = 1 ↔ ∃ c : α → ℤ, ∑ x ∈ s, c x * (f x : ℤ) = 1 := by
  classical
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by
    simpa using (hc ▸ Finset.dvd_sum fun x hx ↦
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hx)) _ :
      ((s.gcd f : ℕ) : ℤ) ∣ 1)))⟩
  let g : α → ℤ := fun x ↦ (f x : ℤ)
  have hmem : (1 : ℤ) ∈ Submodule.span ℤ (g '' (s : Set α)) := by
    change (1 : ℤ) ∈ Ideal.span (g '' (s : Set α))
    let d : ℤ := Submodule.IsPrincipal.generator (Ideal.span (g '' (s : Set α)))
    have hd : Ideal.span (g '' (s : Set α)) = Ideal.span {d} :=
      (Submodule.IsPrincipal.span_singleton_generator _).symm
    have hnat : d.natAbs ∣ s.gcd f := Finset.dvd_gcd fun x hx ↦ by
      have hgmem : g x ∈ Ideal.span {d} := hd ▸ Ideal.subset_span ⟨x, hx, rfl⟩
      exact Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp hgmem)
    rw [hd, Ideal.span_singleton_eq_top.mpr (Int.isUnit_iff_natAbs_eq.mpr
      (Nat.eq_one_of_dvd_one (hg ▸ hnat)))]; trivial
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem; obtain ⟨l, hl, hsum⟩ := hmem
  exact ⟨fun x ↦ l x, (Finset.sum_subset (fun x hx ↦ hl hx) fun x _ hx ↦ by
    simp [Finsupp.notMem_support_iff.mp hx]).symm.trans (by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsum)⟩

variable {a : Fin N → ℕ} {K : Matrix (Fin N) (Fin (N - 1)) ℤ}

/-- A well-formed weight tuple has overall gcd `1`. -/
theorem IsWellFormedWPS.gcd_eq_one (ha : IsWellFormedWPS a) :
    (Finset.univ : Finset (Fin N)).gcd a = 1 :=
  Nat.eq_one_of_dvd_one (ha.2.2 ⟨0, by have := ha.1; omega⟩ ▸
    Finset.dvd_gcd fun i _ ↦ Finset.gcd_dvd (Finset.mem_univ i))

/-- The weight sum of a well-formed weighted projective space is at least `2`. -/
theorem IsWellFormedWPS.two_le_wpsSum (ha : IsWellFormedWPS a) : 2 ≤ wpsSum a := by
  rw [wpsSum_def]
  exact ha.1.trans ((by simp : N = ∑ _i : Fin N, 1).trans_le (Finset.sum_le_sum fun i _ ↦ ha.2.1 i))

/-- Every individual weight of a well-formed WPS is strictly smaller than `wpsSum a`. -/
theorem IsWellFormedWPS.lt_wpsSum (ha : IsWellFormedWPS a) (i : Fin N) : a i < wpsSum a := by
  obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin N)).card by
    rw [Finset.card_univ, Fintype.card_fin]; exact ha.1) i
  have hpos : 0 < ∑ k ∈ Finset.univ.erase i, a k :=
    Finset.sum_pos (fun k _ ↦ ha.2.1 k) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  rw [wpsSum_def, ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]; omega

private theorem exists_bezout_univ (ha : IsWellFormedWPS a) :
    ∃ c : Fin N → ℤ, ∑ i : Fin N, (a i : ℤ) * c i = 1 := by
  obtain ⟨c, hc⟩ := (finset_nat_gcd_eq_one_iff Finset.univ a).mp ha.gcd_eq_one
  exact ⟨c, by simpa [mul_comm] using hc⟩

private theorem exists_wpsRowLin_section (ha : IsWellFormedWPS a) :
    ∃ s : ℤ →ₗ[ℤ] (Fin N → ℤ), ∀ y : ℤ, wpsRowLin a (s y) = y := by
  obtain ⟨c0, hc0⟩ := exists_bezout_univ ha
  exact ⟨LinearMap.smulRight LinearMap.id c0, fun y ↦ by
    change wpsRowLin a (y • c0) = y; rw [map_smul, wpsRowLin_apply, hc0, smul_eq_mul, mul_one]⟩

/-- For any well-formed weight tuple `a`, `wpsRowLin a : ℤ^N → ℤ` is surjective. -/
theorem IsWellFormedWPS.surjective_wpsRowLin (ha : IsWellFormedWPS a) :
    Function.Surjective (wpsRowLin a) := by
  obtain ⟨s, hs⟩ := exists_wpsRowLin_section ha; exact fun y ↦ ⟨s y, hs y⟩

/-- Weighted linear relation `∑ j, a_j • K j = 0` for any WPS kernel basis `K`. -/
theorem IsWPSKernelBasis.sum_weight_smul_row (hK : IsWPSKernelBasis a K) :
    ∑ j : Fin N, (a j : ℤ) • K j = 0 := by
  ext c
  have hmem : K.mulVecLin (Pi.single c 1) ∈ LinearMap.range K.mulVecLin := ⟨Pi.single c 1, rfl⟩
  have h0 := LinearMap.mem_ker.mp (hK.range_eq_ker ▸ hmem)
  simpa [wpsRowLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply] using h0

private theorem sum_wps_weight_smul_rayVec (hK : IsWPSKernelBasis a K) :
    ∑ j : Fin N, (a j : ℝ) • wpsRayVec K j = 0 := by
  ext c; simpa [Finset.sum_apply, wpsRayVec_apply] using
    congrArg (Int.cast : ℤ → ℝ) (congrFun hK.sum_weight_smul_row c)

/-- Every well-formed WPS weight tuple admits an `N × (N - 1)` integral kernel basis. -/
theorem exists_isWPSKernelBasis (ha : IsWellFormedWPS a) :
    ∃ K : Matrix (Fin N) (Fin (N - 1)) ℤ, IsWPSKernelBasis a K := by
  obtain ⟨s, hs⟩ := exists_wpsRowLin_section ha
  let L := LinearMap.ker (wpsRowLin a)
  let e : (L × ℤ) ≃ₗ[ℤ] (Fin N → ℤ) := LinearEquiv.ofLinearMap (LinearMap.coprod L.subtype s)
    (LinearMap.prod (LinearMap.codRestrict L (LinearMap.id - s.comp (wpsRowLin a)) fun x ↦ by
      change wpsRowLin a (x - s (wpsRowLin a x)) = 0; rw [map_sub, hs, sub_self]) (wpsRowLin a))
    (by ext x; simp) (by
      apply LinearMap.ext; rintro ⟨⟨k, hk⟩, y⟩; have hk0 := LinearMap.mem_ker.mp hk
      exact Prod.ext (Subtype.ext (by ext i; simp [hk0, hs]))
        (by change wpsRowLin a (k + s y) = y; rw [map_add, hk0, hs, zero_add]))
  have hrank : Module.finrank ℤ L = N - 1 := by
    have htot := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at htot
    have := ha.1; omega
  let b : Module.Basis (Fin (N - 1)) ℤ L := (Module.Free.chooseBasis ℤ L).reindex
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]))
  let K : Matrix (Fin N) (Fin (N - 1)) ℤ := Matrix.of fun j c ↦ (b c : Fin N → ℤ) j
  have hKmul : ∀ v, K.mulVecLin v = ∑ c : Fin (N - 1), v c • (b c : Fin N → ℤ) := fun v ↦ by
    ext j; simp [K, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  refine ⟨K, fun v1 v2 hv ↦ by
      have hL : (∑ c : Fin (N - 1), v1 c • b c) = ∑ c : Fin (N - 1), v2 c • b c :=
        Subtype.ext (by simpa [hKmul] using hv)
      ext c; simpa [map_sum, map_smul, Finsupp.single_apply] using congrArg (fun u ↦ b.repr u c) hL,
    by ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
       refine ⟨fun ⟨v, hv⟩ ↦ by
           rw [← hv, hKmul, map_sum]
           exact Finset.sum_eq_zero fun c _ ↦ by
             rw [map_smul, LinearMap.mem_ker.mp (b c).2, smul_zero],
         fun hx ↦ ⟨fun c ↦ b.repr ⟨x, hx⟩ c, by
           rw [hKmul]; ext j
           have hj : ((∑ c : Fin (N - 1), (b.repr ⟨x, hx⟩) c • b c : L) : Fin N → ℤ) j = x j :=
             congrArg (fun u : L ↦ (u : Fin N → ℤ) j) (b.sum_repr ⟨x, hx⟩)
           simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
             smul_eq_mul] at hj
           simpa [Finset.sum_apply] using hj⟩⟩⟩

/-- Dual exactness over `ℤ`: `Kᵀ.mulVecLin` is surjective for any WPS kernel basis `K`. -/
theorem IsWPSKernelBasis.surjective_transpose_mulVecLin (ha : IsWellFormedWPS a)
    (hK : IsWPSKernelBasis a K) : Function.Surjective Kᵀ.mulVecLin := by
  obtain ⟨s, hs⟩ := exists_wpsRowLin_section ha
  have hproj : ∀ x : Fin N → ℤ, ∃! v : Fin (N - 1) → ℤ, K.mulVecLin v = x - s (wpsRowLin a x) :=
    fun x ↦ by
      obtain ⟨v, hv⟩ : x - s (wpsRowLin a x) ∈ LinearMap.range K.mulVecLin := by
        rw [hK.range_eq_ker, LinearMap.mem_ker, map_sub, hs, sub_self]
      exact ⟨v, hv, fun v' hv' ↦ hK.injective (hv'.trans hv.symm)⟩
  let pFun : (Fin N → ℤ) → (Fin (N - 1) → ℤ) := fun x ↦ (hproj x).choose
  have hpFun : ∀ x : Fin N → ℤ, K.mulVecLin (pFun x) = x - s (wpsRowLin a x) :=
    fun x ↦ (hproj x).choose_spec.1
  let p : (Fin N → ℤ) →ₗ[ℤ] (Fin (N - 1) → ℤ) :=
    { toFun := pFun
      map_add' := fun x y ↦ hK.injective (by
        rw [map_add, hpFun (x + y), hpFun x, hpFun y, map_add, map_add]; abel)
      map_smul' := fun c x ↦ hK.injective (by
        rw [RingHom.id_apply, map_smul, hpFun (c • x), hpFun x, map_smul, map_smul, smul_sub]) }
  have hpK : ∀ v, p (K.mulVecLin v) = v := fun v ↦ hK.injective (by
    have h0 : wpsRowLin a (K.mulVecLin v) = 0 :=
      LinearMap.mem_ker.mp (hK.range_eq_ker ▸ (⟨v, rfl⟩ : K.mulVecLin v ∈ LinearMap.range _))
    change K.mulVecLin (pFun (K.mulVecLin v)) = K.mulVecLin v
    rw [hpFun (K.mulVecLin v), h0, map_zero, sub_zero])
  intro y; refine ⟨fun j ↦ dotProduct y (p (Pi.single j 1)), ?_⟩
  ext c; have h3 : dotProduct y (p (K.mulVecLin (Pi.single c 1))) = y c := by
    rw [hpK]; simp [dotProduct, Pi.single_apply]
  rw [show K.mulVecLin (Pi.single c 1) = ∑ j : Fin N, K j c • Pi.single j 1 by
    ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply], map_sum] at h3
  simp only [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h3
  change (Kᵀ.mulVec fun j ↦ dotProduct y (p (Pi.single j 1))) c = y c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; simpa [dotProduct] using h3

/-- Dual exactness over any commutative ring `R`: `∑ j, z j • K j = 0` iff `z = s • a`. -/
theorem IsWPSKernelBasis.sum_smul_row_eq_zero_iff {R : Type*} [CommRing R] (ha : IsWellFormedWPS a)
    (hK : IsWPSKernelBasis a K) (z : Fin N → R) :
    (∑ j : Fin N, z j • (fun c ↦ (K j c : R))) = 0 ↔
      ∃ s : R, ∀ j : Fin N, z j = s * (a j : R) := by
  obtain ⟨c0, hc0⟩ := exists_bezout_univ ha
  refine ⟨fun hz ↦ ?_, fun ⟨s, hs⟩ ↦ by
    ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h0 : ∑ j : Fin N, (a j : R) * (K j c : R) = 0 := by
      simpa [Finset.sum_apply] using congrArg (Int.cast : ℤ → R) (congrFun hK.sum_weight_smul_row c)
    rw [show ∑ j : Fin N, z j * (K j c : R) = s * ∑ j : Fin N, (a j : R) * (K j c : R) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hs j]; ring, h0, mul_zero]⟩
  have hz_ker : ∀ u : Fin N → ℤ, wpsRowLin a u = 0 → ∑ j : Fin N, z j * (u j : R) = 0 := by
    intro u hu; obtain ⟨v, rfl⟩ : u ∈ LinearMap.range K.mulVecLin := hK.range_eq_ker.symm ▸ hu
    rw [show ∑ j : Fin N, z j * ((K.mulVecLin v j : ℤ) : R) =
        ∑ c : Fin (N - 1), (∑ j : Fin N, z j * (K j c : R)) * (v c : R) by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Finset.sum_eq_zero fun c _ ↦ by
      have hc := congrFun hz c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      rw [hc, zero_mul]
  refine ⟨∑ k : Fin N, z k * (c0 k : R), fun j ↦ ?_⟩
  have hdot := hz_ker (Pi.single j 1 - (a j : ℤ) • c0) (by
    rw [map_sub, map_smul, wpsRowLin_apply, wpsRowLin_apply, hc0]; simp [Pi.single_apply])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, mul_sub, Finset.sum_sub_distrib] at hdot
  rw [show ∑ k : Fin N, z k * (((Pi.single j (1 : ℤ) : Fin N → ℤ) k : ℤ) : R) = z j by
    simp [Pi.single_apply], sub_eq_zero] at hdot
  rw [hdot, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every row `K k` of a well-formed WPS kernel basis is primitive in `ℤ^{N-1}`. -/
theorem IsWellFormedWPS.isPrimitive_row (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    (k : Fin N) : TauCeti.IsPrimitive (K k) := by
  classical
  obtain ⟨c, hc⟩ := (finset_nat_gcd_eq_one_iff (Finset.univ.erase k) a).mp (ha.2.2 k)
  let x' : Fin N → ℤ := fun j ↦ if j = k then 0 else (a k : ℤ) * c j
  obtain ⟨v, hv⟩ : Pi.single k 1 - x' ∈ LinearMap.range K.mulVecLin := by
    rw [hK.range_eq_ker, LinearMap.mem_ker, map_sub, show wpsRowLin a x' = (a k : ℤ) by
      rw [wpsRowLin_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [x', ite_true, mul_zero, zero_add]
      rw [show ∑ j ∈ Finset.univ.erase k, (a j : ℤ) * (if j = k then 0 else (a k : ℤ) * c j) =
          (a k : ℤ) * ∑ j ∈ Finset.univ.erase k, c j * (a j : ℤ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [(Finset.mem_erase.mp hj).1, ite_false]; ring, hc, mul_one], wpsRowLin_apply]
    simp [Pi.single_apply]
  rw [TauCeti.isPrimitive_def]
  exact ⟨⟨⟨fun u ↦ dotProduct u v, fun u1 u2 ↦ add_dotProduct u1 u2 v⟩,
    fun r u ↦ smul_dotProduct r u v⟩,
    by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, x'] using congrFun hv k⟩

/-- Distinct rows of a well-formed WPS kernel basis generate distinct rays in `ℝ^{N-1}`. -/
theorem IsWellFormedWPS.row_not_pos_smul (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {p q : Fin N} (hpq : p ≠ q) {c : ℝ} (hc : 0 < c) :
    (fun k ↦ (K p k : ℝ)) ≠ c • (fun k ↦ (K q k : ℝ)) := by
  classical
  intro heq; let z : Fin N → ℝ := fun j ↦ if j = p then 1 else if j = q then -c else 0
  obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha z).mp (by
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin N))), Finset.sum_pair hpq]
    · simp only [z, ite_true, hpq.symm, ite_false, one_smul, neg_smul, heq, add_neg_cancel]
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [z, hj.1, hj.2])
  have hp : (1 : ℝ) = s * (a p : ℝ) := by simpa [z] using hs p
  have hq : -c = s * (a q : ℝ) := by simpa [z, hpq.symm] using hs q
  nlinarith [Nat.cast_pos (α := ℝ).mpr (ha.2.1 p), Nat.cast_pos (α := ℝ).mpr (ha.2.1 q)]

/-- The rows of a well-formed WPS kernel basis are pairwise distinct. -/
theorem IsWellFormedWPS.row_injective (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    Function.Injective K :=
  fun _ _ hpq ↦ by_contra fun hne ↦ ha.row_not_pos_smul hK hne zero_lt_one (by ext k; simp [hpq])

/-- On every proper subset `I ⊂ Fin N`, `{e_j | j ∈ I}` is `ℝ`-linearly independent. -/
theorem linearIndepOn_wpsRayVec_of_ne_univ (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I : Finset (Fin N)} (hI : I ≠ Finset.univ) :
    LinearIndepOn ℝ (wpsRayVec K) (I : Set (Fin N)) := by
  classical
  obtain ⟨k, hk⟩ := exists_notMem_of_ne_univ hI
  rw [linearIndepOn_iff']; intro t g ht hsum i hi
  let z : Fin N → ℝ := fun j ↦ if j ∈ t then g j else 0
  obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha z).mp (by
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ t)]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [z, hj, wpsRayVec_eq_cast]
    · exact fun j _ hj ↦ by simp [z, hj])
  have hs0 : s = 0 := (mul_eq_zero.mp (by
    simpa [z, show k ∉ t from fun h ↦ hk (ht h)] using (hs k).symm)).resolve_right
    (Nat.cast_pos.mpr (ha.2.1 k)).ne'
  simpa [z, hi, hs0] using hs i

/-- Every cone `wpsCone K I` (`I ≠ Finset.univ`) is a simplicial toric cone. -/
theorem isSimplicialCone_wpsCone (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I : Finset (Fin N)} (hI : I ≠ Finset.univ) :
    TauCeti.Toric.IsSimplicialCone (intCastMap (N - 1)) (wpsCone K I) := by
  classical
  have hv := linearIndepOn_wpsRayVec_of_ne_univ ha hK hI
  have hcone := wpsCone_eq_hull_range_sub K I
  exact ⟨⟨TauCeti.Toric.isLatticeRational_iff.mpr ⟨I.image (fun j ↦ K j), by
      rw [wpsCone_def]; congr 1; ext x; simp [wpsRayVec]⟩,
    hcone ▸ PointedCone.salient_hull_range hv⟩, Set.range (fun r : I ↦ wpsRayVec K r.1),
    Set.finite_range _, (linearIndepOn_id_range_iff hv.injective).mpr hv, hcone.symm⟩

/-- The faces of `wpsCone K I` (`I ≠ Finset.univ`) are precisely `wpsCone K J` for `J ⊆ I`. -/
theorem isFaceOf_wpsCone_iff (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I : Finset (Fin N)} (hI : I ≠ Finset.univ) (τ : PointedCone ℝ (Fin (N - 1) → ℝ)) :
    τ.IsFaceOf (wpsCone K I) ↔ ∃ J : Finset (Fin N), J ⊆ I ∧ τ = wpsCone K J := by
  classical
  have hv := linearIndepOn_wpsRayVec_of_ne_univ ha hK hI
  have hcone := wpsCone_eq_hull_range_sub K I
  constructor
  · intro hτ; let F : (wpsCone K I).Face := ⟨τ, hτ⟩
    refine ⟨I.filter fun j ↦ wpsRayVec K j ∈ τ, Finset.filter_subset _ _,
      (F.eq_hull_image hcone).trans ?_⟩
    conv_rhs => rw [wpsCone_def]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨j, hjI, hjτ, h⟩ ↦ ⟨j, ⟨hjI, hjτ⟩, h⟩, fun ⟨j, ⟨hjI, hjτ⟩, h⟩ ↦ ⟨j, hjI, hjτ, h⟩⟩
  · rintro ⟨J, hJI, rfl⟩
    have hA : wpsCone K J = PointedCone.hull ℝ ((fun r : I ↦ wpsRayVec K r.1) '' {r | r.1 ∈ J}) :=
      by rw [wpsCone_def]; congr 1; ext x
         exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hJI hj⟩, hj, h⟩, fun ⟨⟨j, _⟩, hj, h⟩ ↦ ⟨j, hj, h⟩⟩
    rw [hA]; exact PointedCone.isFaceOf_hull_image hv hcone _

/-- Any two proper cones of `ℙ(a₁, ..., a_N)` intersect along `wpsCone K (I₁ ∩ I₂)`. -/
theorem wpsCone_inf (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I₁ I₂ : Finset (Fin N)} (hI₁ : I₁ ≠ Finset.univ) (hI₂ : I₂ ≠ Finset.univ) :
    wpsCone K I₁ ⊓ wpsCone K I₂ = wpsCone K (I₁ ∩ I₂) := by
  classical
  have hmono : ∀ {A B : Finset (Fin N)}, A ⊆ B → wpsCone K A ≤ wpsCone K B := fun hAB ↦ by
    rw [wpsCone_def, wpsCone_def]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hAB))
  refine le_antisymm (fun x hx ↦ ?_)
    (le_inf (hmono Finset.inter_subset_left) (hmono Finset.inter_subset_right))
  obtain ⟨α, hα0, hαs, hαsum⟩ := (mem_wpsCone_iff K I₁ x).mp hx.1
  obtain ⟨β, hβ0, hβs, hβsum⟩ := (mem_wpsCone_iff K I₂ x).mp hx.2
  have hαall : ∑ j : Fin N, α j • wpsRayVec K j = x :=
    (Finset.sum_subset (Finset.subset_univ I₁) fun j _ hj ↦ by simp [hαs j hj]).symm.trans hαsum
  have hβall : ∑ j : Fin N, β j • wpsRayVec K j = x :=
    (Finset.sum_subset (Finset.subset_univ I₂) fun j _ hj ↦ by simp [hβs j hj]).symm.trans hβsum
  obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha (fun j ↦ α j - β j)).mp (by
    simp only [sub_smul, Finset.sum_sub_distrib, ← wpsRayVec_eq_cast, hαall, hβall, sub_self])
  obtain ⟨k₁, hk₁⟩ := exists_notMem_of_ne_univ hI₁; obtain ⟨k₂, hk₂⟩ := exists_notMem_of_ne_univ hI₂
  have hs0 : s = 0 := by
    have h1 := hs k₁; rw [hαs k₁ hk₁, zero_sub] at h1
    have h2 := hs k₂; rw [hβs k₂ hk₂, sub_zero] at h2
    nlinarith [hβ0 k₁, hα0 k₂, Nat.cast_pos (α := ℝ).mpr (ha.2.1 k₁),
      Nat.cast_pos (α := ℝ).mpr (ha.2.1 k₂)]
  have hzero : ∀ j, j ∉ I₁ ∩ I₂ → α j = 0 := fun j hj ↦
    (not_and_or.mp (mt Finset.mem_inter.mpr hj)).elim (hαs j) fun h2 ↦
      (by have := hs j; rw [hs0, zero_mul] at this; linarith : α j = β j).trans (hβs j h2)
  exact (mem_wpsCone_iff K _ x).mpr ⟨α, hα0, hzero,
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hzero j hj]).trans hαall⟩

/-- Completeness of the WPS cones: every vector lies in `wpsCone K (Finset.univ.erase k₀)`. -/
theorem exists_ne_univ_mem_wpsCone (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    (v : Fin (N - 1) → ℝ) : ∃ k₀ : Fin N, v ∈ wpsCone K (Finset.univ.erase k₀) := by
  classical
  choose xvec hxvec using fun c : Fin (N - 1) ↦
    hK.surjective_transpose_mulVecLin ha (Pi.single c (1 : ℤ))
  let c₀ : Fin N → ℝ := fun j ↦ ∑ c : Fin (N - 1), v c * (xvec c j : ℝ)
  have hc₀_sum : ∑ j : Fin N, c₀ j • wpsRayVec K j = v := by
    ext d; simp only [c₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wpsRayVec_apply,
      Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ ↦ by
      have hc := congrArg (Int.cast : ℤ → ℝ) (congrFun (hxvec c) d)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Int.cast_sum, Int.cast_mul] at hc
      change ∑ j : Fin N, v c * (xvec c j : ℝ) * (K j d : ℝ) =
        v c * (((Pi.single c (1 : ℤ) : Fin (N - 1) → ℤ) d : ℤ) : ℝ)
      rw [← hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp [Pi.single_apply]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ c₀ j / (a j : ℝ))
    ⟨⟨0, by have := ha.1; omega⟩, Finset.mem_univ _⟩
  let c : Fin N → ℝ := fun j ↦ c₀ j - (c₀ k₀ / (a k₀ : ℝ)) * (a j : ℝ)
  have hck₀ : c k₀ = 0 := by
    dsimp [c]; rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr (ha.2.1 k₀)).ne', sub_self]
  refine ⟨k₀, (mem_wpsCone_iff K _ v).mpr ⟨c, fun j ↦ by
      have := (le_div_iff₀ (Nat.cast_pos.mpr (ha.2.1 j))).mp (hk₀ j (Finset.mem_univ j))
      dsimp [c]; linarith,
    fun j hj ↦ (show j = k₀ by simpa using hj) ▸ hck₀, by
      rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [show j = k₀ by simpa using hj, hck₀, zero_smul]]
      simp only [c, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc₀_sum,
        sum_wps_weight_smul_rayVec hK, smul_zero, sub_zero]⟩⟩

/-- The canonical complete simplicial `TauCeti.Toric.Fan` of `ℙ(a₁, ..., a_N)`. -/
noncomputable def wpsFan (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    TauCeti.Toric.Fan (intCastMap (N - 1)) where
  lattice := isIntegralLattice_intCastMap (N - 1)
  cones := {σ | ∃ I : Finset (Fin N), I ≠ Finset.univ ∧ σ = wpsCone K I}
  finite_cones := (Set.finite_range (wpsCone K)).subset fun _ ⟨I, _, h⟩ ↦ ⟨I, h.symm⟩
  isToricCone := fun _ ⟨_, hI, h⟩ ↦ h ▸ (isSimplicialCone_wpsCone ha hK hI).toIsToricCone
  mem_of_isFaceOf := fun _ τ ⟨I, hI, h⟩ hτ ↦ by
    subst h; obtain ⟨J, hJI, rfl⟩ := (isFaceOf_wpsCone_iff ha hK hI τ).mp hτ
    exact ⟨J, fun hJu ↦ hI (Finset.eq_univ_iff_forall.mpr fun x ↦
      hJI (hJu ▸ Finset.mem_univ x)), rfl⟩
  inf_isFaceOf_left := fun _ _ ⟨I₁, hI₁, h₁⟩ ⟨I₂, hI₂, h₂⟩ ↦ by
    subst h₁; subst h₂; rw [wpsCone_inf ha hK hI₁ hI₂]
    exact (isFaceOf_wpsCone_iff ha hK hI₁ _).mpr ⟨I₁ ∩ I₂, Finset.inter_subset_left, rfl⟩

theorem mem_wpsFan_cones (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    (σ : PointedCone ℝ (Fin (N - 1) → ℝ)) :
    σ ∈ (wpsFan ha hK).cones ↔ ∃ I : Finset (Fin N), I ≠ Finset.univ ∧ σ = wpsCone K I := by rfl

/-- The toric fan of any well-formed weighted projective space is complete. -/
theorem isComplete_wpsFan (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    (wpsFan ha hK).IsComplete := by
  classical
  rw [TauCeti.Toric.Fan.isComplete_iff]; intro v
  obtain ⟨k₀, hv⟩ := exists_ne_univ_mem_wpsCone ha hK v
  exact ⟨wpsCone K (Finset.univ.erase k₀), ⟨_, erase_univ_ne_univ k₀, rfl⟩, hv⟩

/-- The toric fan of any well-formed weighted projective space is simplicial. -/
theorem isSimplicial_wpsFan (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    (wpsFan ha hK).IsSimplicial :=
  TauCeti.Toric.Fan.isSimplicial_iff.mpr fun _ ⟨_, hI, h⟩ ↦ h ▸ isSimplicialCone_wpsCone ha hK hI

private theorem wpsRayVec_mem_wpsCone_iff (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I : Finset (Fin N)} (hI : I ≠ Finset.univ) (j : Fin N) :
    wpsRayVec K j ∈ wpsCone K I ↔ j ∈ I := by
  classical
  refine ⟨fun hmem ↦ by_contra fun hnot ↦ ?_,
      fun hj ↦ by rw [wpsCone_def]; exact PointedCone.subset_hull ⟨j, hj, rfl⟩⟩
  have hsng : ({j} : Finset (Fin N)) ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; simp at this; have := ha.1; omega
  have hinf : wpsCone K {j} ⊓ wpsCone K I = ⊥ := by
    rw [wpsCone_inf ha hK hsng hI, show ({j} : Finset (Fin N)) ∩ I = ∅ by
      ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hk⟩; exact hnot hk, wpsCone_def]; simp
  have hbot : wpsRayVec K j ∈ (⊥ : PointedCone ℝ (Fin (N - 1) → ℝ)) :=
    hinf ▸ ⟨by rw [wpsCone_def]; exact PointedCone.subset_hull ⟨j, by simp, rfl⟩, hmem⟩
  rw [Submodule.mem_bot] at hbot
  exact (ha.isPrimitive_row hK j).ne_zero ((isIntegralLattice_intCastMap (N - 1)).injective
    (by simpa [wpsRayVec] using hbot))

private theorem wpsCone_le_iff_subset (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {I₁ I₂ : Finset (Fin N)} (hI₁ : I₁ ≠ Finset.univ) (hI₂ : I₂ ≠ Finset.univ) :
    wpsCone K I₁ ≤ wpsCone K I₂ ↔ I₁ ⊆ I₂ :=
  ⟨fun hle j hj ↦ (wpsRayVec_mem_wpsCone_iff ha hK hI₂ j).mp
      (hle ((wpsRayVec_mem_wpsCone_iff ha hK hI₁ j).mpr hj)),
   fun hsub ↦ by
    rw [wpsCone_def, wpsCone_def]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))⟩

/-- The maximal cones of `wpsFan ha hK` are precisely `wpsCone K (Finset.univ.erase k)`. -/
theorem maximal_mem_wpsFan_cones_iff (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    (σ : PointedCone ℝ (Fin (N - 1) → ℝ)) :
    Maximal (· ∈ (wpsFan ha hK).cones) σ ↔ ∃ k : Fin N, σ = wpsCone K (Finset.univ.erase k) := by
  classical
  refine ⟨fun hmax ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨⟨_, erase_univ_ne_univ k, rfl⟩, fun _ ⟨J, hJ, h⟩ hle ↦
    by subst h; have hsub := (wpsCone_le_iff_subset ha hK (erase_univ_ne_univ k) hJ).mp hle
       have hJk : k ∉ J := fun hk' ↦ hJ (Finset.eq_univ_iff_forall.mpr fun j ↦
         if hjk : j = k then hjk ▸ hk' else hsub (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩))
       exact (wpsCone_le_iff_subset ha hK hJ (erase_univ_ne_univ k)).mpr fun j hj ↦
         Finset.mem_erase.mpr ⟨fun h ↦ hJk (h ▸ hj), Finset.mem_univ j⟩⟩⟩
  obtain ⟨I, hI, rfl⟩ := (mem_wpsFan_cones ha hK σ).mp hmax.prop
  obtain ⟨k, hk⟩ := exists_notMem_of_ne_univ hI
  have hle := (wpsCone_le_iff_subset ha hK hI (erase_univ_ne_univ k)).mpr fun j hj ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ hj), Finset.mem_univ j⟩
  exact ⟨k, le_antisymm hle (hmax.le_of_ge ⟨_, erase_univ_ne_univ k, rfl⟩ hle)⟩

/-- The origin lies in the fan polytope `wpsPolytope K` of any well-formed WPS. -/
theorem zero_mem_wpsPolytope (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    (0 : Fin (N - 1) → ℝ) ∈ wpsPolytope K := by
  have hS : (0 : ℝ) < (wpsSum a : ℝ) := Nat.cast_pos.mpr (by have := ha.two_le_wpsSum; omega)
  refine (mem_convexHull_range_iff _ _).mpr ⟨fun j ↦ (a j : ℝ) / (wpsSum a : ℝ),
    fun j ↦ div_nonneg (Nat.cast_nonneg _) hS.le,
    by rw [← Finset.sum_div, show (∑ j : Fin N, (a j : ℝ)) = wpsSum a by
        rw [wpsSum_def]; push_cast; rfl, div_self hS.ne'],
    by simp_rw [div_eq_inv_mul, mul_smul]
       rw [← Finset.smul_sum, sum_wps_weight_smul_rayVec hK, smul_zero]⟩

private theorem mem_wpsPolytope_of_sub_sum (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K)
    {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hle : ∑ i : Fin N, w i ≤ 1) :
    (∑ i : Fin N, w i • wpsRayVec K i) ∈ wpsPolytope K := by
  let t : ℝ := ∑ i : Fin N, w i
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hw0 i
  by_cases h0 : t = 0
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp h0 i (Finset.mem_univ i),
        zero_smul]]
    exact zero_mem_wpsPolytope ha hK
  · have ht : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    rw [show ∑ i : Fin N, w i • wpsRayVec K i =
        (1 - t) • (0 : Fin (N - 1) → ℝ) + t • ∑ i : Fin N, (w i / t) • wpsRayVec K i by
      rw [smul_zero, zero_add, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ht.ne'],
      wpsPolytope_def]
    exact (convex_convexHull ℝ _) (zero_mem_wpsPolytope ha hK)
      ((mem_convexHull_range_iff _ _).mpr ⟨fun i ↦ w i / t, fun i ↦ div_nonneg (hw0 i) ht.le,
        by rw [← Finset.sum_div, div_self ht.ne'], rfl⟩) (sub_nonneg.mpr hle) ht0 (by ring)

private theorem primitiveGenerator_wpsCone_equiv (ha : IsWellFormedWPS a)
    (hK : IsWPSKernelBasis a K) {I : Finset (Fin N)} (hI : I ≠ Finset.univ)
    (hσ : TauCeti.Toric.IsToricCone (intCastMap (N - 1)) (wpsCone K I)) :
    ∃ e : TauCeti.Toric.ToricRay (wpsCone K I) ≃ I,
      ∀ ρ, TauCeti.Toric.primitiveGenerator (isIntegralLattice_intCastMap (N - 1)) hσ ρ =
        K (e ρ).1 := by
  have hv := linearIndepOn_wpsRayVec_of_ne_univ ha hK hI
  have hcone := wpsCone_eq_hull_range_sub K I
  let e := TauCeti.Toric.toricRayEquivOfLinearIndependent (fun r : I ↦ wpsRayVec K r.1) hv hcone
  exact ⟨e, fun ρ ↦ ((TauCeti.Toric.isPrimitiveGenerator_iff.mpr
    ⟨(TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent _ hv hcone ρ (e ρ)).mpr rfl,
      ha.isPrimitive_row hK (e ρ).1⟩).eq_primitiveGenerator _ hσ).symm⟩

/-- `wpsFan ha hK` has terminal singularities iff `wpsPolytope K` is mostly empty. -/
theorem isTerminalFan_wpsFan_iff_isTerminalWPSPolytope (ha : IsWellFormedWPS a)
    (hK : IsWPSKernelBasis a K) : IsTerminalFan (wpsFan ha hK) ↔ IsTerminalWPSPolytope K := by
  classical
  rw [isTerminalFan_iff, isTerminalWPSPolytope_iff]
  refine ⟨fun hterm z hzP ↦ ?_, fun hme σ hmax ↦ ?_⟩
  · obtain ⟨k, hzk⟩ := exists_ne_univ_mem_wpsCone ha hK (intCastMap (N - 1) z)
    let I := Finset.univ.erase k
    obtain ⟨hσ, φ, hφ_one, hφ_term⟩ := (isTerminalMaximalCone_iff ..).mp
      (hterm _ ((maximal_mem_wpsFan_cones_iff ha hK _).mpr ⟨k, rfl⟩))
    obtain ⟨e, he⟩ := primitiveGenerator_wpsCone_equiv ha hK (erase_univ_ne_univ k)
      ((wpsFan ha hK).isToricCone hσ)
    have hφI : ∀ j ∈ I, φ (wpsRayVec K j) = 1 := fun j hj ↦ by
      have h1 := hφ_one (e.symm ⟨j, hj⟩)
      change φ (intCastMap (N - 1) (TauCeti.Toric.primitiveGenerator _ _ _)) = 1 at h1
      rwa [he, Equiv.apply_symm_apply] at h1
    have hφk : φ (wpsRayVec K k) < 1 := by
      have h0 : ∑ j : Fin N, (a j : ℝ) * φ (wpsRayVec K j) = 0 := by
        simpa [map_sum, map_smul, smul_eq_mul] using congrArg φ (sum_wps_weight_smul_rayVec hK)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_congr rfl fun j hj ↦ by rw [hφI j hj, mul_one]] at h0
      obtain ⟨j, _, hjk⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin N)).card by
        rw [Finset.card_univ, Fintype.card_fin]; exact ha.1) k
      nlinarith [Nat.cast_pos (α := ℝ).mpr (ha.2.1 k), Finset.sum_pos
        (fun r _ ↦ Nat.cast_pos (α := ℝ).mpr (ha.2.1 r))
        ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩]
    refine (hφ_term z hzk ?_).elim Or.inl fun ⟨ρ, hρ⟩ ↦ Or.inr ⟨(e ρ).1, by simpa [he ρ] using hρ⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := (mem_convexHull_range_iff _ _).mp hzP
    rw [← hwx, map_sum, ← hw1]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
    have hj1 : φ (wpsRayVec K j) ≤ 1 :=
      if hj : j ∈ I then (hφI j hj).le else (show j = k by simpa [I] using hj) ▸ hφk.le
    nlinarith [hw0 j]
  · obtain ⟨k, rfl⟩ := (maximal_mem_wpsFan_cones_iff ha hK σ).mp hmax
    let I := Finset.univ.erase k
    have hσ : wpsCone K I ∈ (wpsFan ha hK).cones := ⟨I, erase_univ_ne_univ k, rfl⟩
    have hv : LinearIndependent ℝ (fun r : I ↦ wpsRayVec K r.1) :=
      linearIndepOn_wpsRayVec_of_ne_univ ha hK (erase_univ_ne_univ k)
    let b : Module.Basis I ℝ (Fin (N - 1) → ℝ) := Module.Basis.mk hv (Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_eq_card_basis (Module.Basis.span hv), Fintype.card_coe]
          change I.card = Module.finrank ℝ (Fin (N - 1) → ℝ)
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
            Module.finrank_fin_fun])).ge
    let φ : (Fin (N - 1) → ℝ) →ₗ[ℝ] ℝ := b.constr ℝ (fun _ ↦ (1 : ℝ))
    have hφI : ∀ j ∈ I, φ (wpsRayVec K j) = 1 := fun j hj ↦ by
      rw [show wpsRayVec K j = b ⟨j, hj⟩ by simp [b], Module.Basis.constr_basis]
    obtain ⟨e, he⟩ := primitiveGenerator_wpsCone_equiv ha hK (erase_univ_ne_univ k)
      ((wpsFan ha hK).isToricCone hσ)
    rw [isTerminalMaximalCone_iff]
    refine ⟨hσ, φ, fun ρ ↦ by
        change φ (intCastMap (N - 1) (TauCeti.Toric.primitiveGenerator _ _ ρ)) = 1
        rw [he ρ]; exact hφI (e ρ).1 (e ρ).2, fun z hzI hφz ↦ ?_⟩
    obtain ⟨c, hc0, hcs, hcsum⟩ := (mem_wpsCone_iff K I _).mp hzI
    have hcall : ∑ j : Fin N, c j • wpsRayVec K j = intCastMap (N - 1) z :=
      (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hcs j hj]).symm.trans hcsum
    have hSle : ∑ j : Fin N, c j ≤ 1 := by
      have h1 := (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ hcs j hj).symm
      have h2 : φ (intCastMap (N - 1) z) = ∑ j ∈ I, c j := by
        rw [← hcsum, map_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [map_smul, smul_eq_mul, hφI j hj, mul_one]
      linarith
    rcases hme z (hcall ▸ mem_wpsPolytope_of_sub_sum ha hK hc0 hSle) with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e.symm ⟨j, (wpsRayVec_mem_wpsCone_iff ha hK
        (erase_univ_ne_univ k) j).mp hzI⟩, ?_⟩
      rw [he, Equiv.apply_symm_apply]

private theorem wps_fract_sum_eq_nat (ha : IsWellFormedWPS a) (k : ℕ) :
    ∃ m : ℕ, m ≤ N - 1 ∧
      ∑ i : Fin N, Int.fract ((k * a i : ℚ) / (wpsSum a : ℚ)) = (m : ℚ) := by
  have hS : (wpsSum a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha.two_le_wpsSum; omega)
  let t : ℤ := (k : ℤ) - ∑ i : Fin N, ⌊(k * a i : ℚ) / (wpsSum a : ℚ)⌋
  have hsum : ∑ i : Fin N, Int.fract ((k * a i : ℚ) / (wpsSum a : ℚ)) = (t : ℚ) := by
    simp only [Int.fract, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [show (∑ i : Fin N, (a i : ℚ)) = (wpsSum a : ℚ) by rw [wpsSum_def]; push_cast; rfl,
      mul_div_cancel_right₀ _ hS]; dsimp [t]; push_cast; rfl
  have ht0 : 0 ≤ t := by
    exact_mod_cast (hsum ▸ Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _ : (0 : ℚ) ≤ (t : ℚ))
  have hlt : (t : ℚ) < (N : ℚ) := hsum ▸ (Finset.sum_lt_sum_of_nonempty
    ⟨⟨0, by have := ha.1; omega⟩, Finset.mem_univ _⟩
    fun _ _ ↦ Int.fract_lt_one _).trans_eq (by simp)
  have htN : t.toNat < N := by
    exact_mod_cast (by rwa [← Int.cast_natCast, Int.toNat_of_nonneg ht0] : (t.toNat : ℚ) < N)
  exact ⟨t.toNat, by omega, hsum.trans (by exact_mod_cast (Int.toNat_of_nonneg ht0).symm)⟩

private theorem wps_dvd_of_forall_fract_zero (ha : IsWellFormedWPS a) {k : ℕ}
    (h0 : ∀ i : Fin N, Int.fract ((k * a i : ℚ) / (wpsSum a : ℚ)) = 0) : wpsSum a ∣ k := by
  have hS : (wpsSum a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha.two_le_wpsSum; omega)
  obtain ⟨c, hc⟩ := exists_bezout_univ ha
  have hdvd : ∀ i : Fin N, (wpsSum a : ℤ) ∣ (k : ℤ) * (a i : ℤ) := fun i ↦ by
    obtain ⟨q, hq⟩ := Int.fract_eq_zero_iff.mp (h0 i)
    exact ⟨q, by exact_mod_cast (by have := (div_eq_iff hS).mp hq.symm; linarith :
      (k : ℚ) * (a i : ℚ) = (wpsSum a : ℚ) * (q : ℚ))⟩
  have heq : (k : ℤ) = ∑ i : Fin N, c i * ((k : ℤ) * (a i : ℤ)) :=
    calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
      _ = (k : ℤ) * ∑ i : Fin N, (a i : ℤ) * c i := by rw [hc]
      _ = ∑ i : Fin N, c i * ((k : ℤ) * (a i : ℤ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact Int.natCast_dvd_natCast.mp (heq ▸ Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd i) _)

private theorem fract_nat_sub_mul_div {S k b : ℕ} (hS : 0 < S) (hk : k ≤ S)
    (hpos : 0 < Int.fract ((k * b : ℚ) / (S : ℚ))) :
    Int.fract ((((S - k : ℕ) : ℚ) * (b : ℚ)) / (S : ℚ)) =
      1 - Int.fract ((k * b : ℚ) / (S : ℚ)) := by
  have hSQ : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hlt := Int.fract_lt_one ((k * b : ℚ) / (S : ℚ))
  rw [show ((((S - k : ℕ) : ℚ) * (b : ℚ)) / (S : ℚ)) =
      (((b : ℤ) - ⌊(k * b : ℚ) / (S : ℚ)⌋ - 1 : ℤ) : ℚ) +
        (1 - Int.fract ((k * b : ℚ) / (S : ℚ))) by
    rw [Nat.cast_sub hk, sub_mul, sub_div, mul_div_cancel_left₀ _ hSQ]
    have := Int.fract_add_floor ((k * b : ℚ) / (S : ℚ)); push_cast; linarith,
    Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

/-- Kasprzyk's Picard-rank-one terminality criterion: `ℙ(a₁, ..., a_N)` with weight sum
`S = wpsSum a` is terminal iff for every `k ∈ {2, ..., S - 2}`,
`∑ i, {k a_i / S} ∈ {2, ..., N - 2}`. -/
theorem isTerminalWPSPolytope_iff_kasprzyk (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K) :
    IsTerminalWPSPolytope K ↔
      ∀ k ∈ Finset.Icc 2 (wpsSum a - 2),
        ∃ m : ℕ, 2 ≤ m ∧ m ≤ N - 2 ∧
          ∑ i : Fin N, Int.fract ((k * a i : ℚ) / (wpsSum a : ℚ)) = (m : ℚ) := by
  classical
  let S : ℕ := wpsSum a; have hS2 : 2 ≤ S := ha.two_le_wpsSum
  have hSQ : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSaQ : (∑ i : Fin N, (a i : ℚ)) = (S : ℚ) := by dsimp [S]; rw [wpsSum_def]; push_cast; rfl
  have hSaR : (∑ i : Fin N, (a i : ℝ)) = (S : ℝ) := by dsimp [S]; rw [wpsSum_def]; push_cast; rfl
  have hfr1 : ∀ i : Fin N, Int.fract ((a i : ℚ) / (S : ℚ)) = (a i : ℚ) / (S : ℚ) := fun i ↦
    Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (ha.lt_wpsSum i))⟩
  have hkey : IsTerminalWPSPolytope K ↔
      ∀ k ∈ Finset.Icc 2 (S - 2), ∑ i : Fin N, Int.fract ((k * a i : ℚ) / (S : ℚ)) ≠ 1 := by
    refine ⟨fun hterm k hk hsum1 ↦ ?_, fun hne ↦ ?_⟩
    · rw [Finset.mem_Icc] at hk
      let v : Fin N → ℚ := fun i ↦ (k * a i : ℚ) / (S : ℚ)
      let w : Fin N → ℝ := fun i ↦ ((Int.fract (v i) : ℚ) : ℝ)
      have hw0 : ∀ i, 0 ≤ w i := fun i ↦ Rat.cast_nonneg.mpr (Int.fract_nonneg (v i))
      have hw1 : ∑ i : Fin N, w i = 1 := by
        simpa [w] using (show ((∑ i : Fin N, Int.fract (v i) : ℚ) : ℝ) = 1 by
          rw [show ∑ i : Fin N, Int.fract (v i) = 1 from hsum1]; simp)
      have hz_eq : intCastMap (N - 1) (-∑ i : Fin N, ⌊v i⌋ • K i) =
          ∑ i : Fin N, w i • wpsRayVec K i := by
        have hv0 : ∑ i : Fin N, (v i : ℝ) • wpsRayVec K i = 0 := by
          rw [show ∑ i : Fin N, (v i : ℝ) • wpsRayVec K i =
              ((k : ℝ) / (S : ℝ)) • ∑ i : Fin N, (a i : ℝ) • wpsRayVec K i by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_smul]; congr 1; dsimp [v]; push_cast; ring,
            sum_wps_weight_smul_rayVec hK, smul_zero]
        rw [show ∑ i : Fin N, w i • wpsRayVec K i = (∑ i : Fin N, (v i : ℝ) • wpsRayVec K i) -
            ∑ i : Fin N, (⌊v i⌋ : ℝ) • wpsRayVec K i by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← sub_smul]; congr 1; dsimp [w]; rw [Int.fract]; push_cast; rfl, hv0, zero_sub]
        ext c; simp [Finset.sum_apply]
      rcases (isTerminalWPSPolytope_iff K).mp hterm (-∑ i : Fin N, ⌊v i⌋ • K i)
          ((mem_convexHull_range_iff _ _).mpr ⟨w, hw0, hw1, hz_eq.symm⟩) with hz0 | ⟨j₀, hzj₀⟩
      · obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha w).mp (by
          simp_rw [← wpsRayVec_eq_cast]; rw [← hz_eq, hz0, map_zero])
        have hs_val : s = 1 / (S : ℝ) := (eq_div_iff hSR).mpr (by
          rw [← hw1, Finset.sum_congr rfl fun i _ ↦ hs i, ← Finset.mul_sum, hSaR])
        have hdvd := wps_dvd_of_forall_fract_zero ha (k := k - 1) fun i ↦ by
          have hwi : Int.fract (v i) = (a i : ℚ) / (S : ℚ) := Rat.cast_injective (α := ℝ) (by
            dsimp [w] at hs; rw [hs i, hs_val]; push_cast; ring)
          rw [show ((((k - 1 : ℕ) : ℚ) * (a i : ℚ)) / (S : ℚ)) = (⌊v i⌋ : ℚ) by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_mul, one_mul, sub_div]
            have hfr := Int.fract_add_floor (v i); dsimp [v] at hwi hfr ⊢; linarith,
            Int.fract_intCast]
        have hle : S ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
        omega
      · obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha fun i ↦ w i - if i = j₀ then 1 else 0).mp
          (by simp_rw [← wpsRayVec_eq_cast, sub_smul, Finset.sum_sub_distrib, ← hz_eq, hzj₀]
              rw [show ∑ i : Fin N, (if i = j₀ then (1 : ℝ) else 0) • wpsRayVec K i =
                intCastMap (N - 1) (K j₀) by simp [wpsRayVec], sub_self])
        have hs0 : s = 0 := (mul_eq_zero.mp (by
          rw [← hSaR, Finset.mul_sum, ← Finset.sum_congr rfl fun i _ ↦ hs i]
          simp [Finset.sum_sub_distrib, hw1])).resolve_right hSR
        have hj0 := hs j₀; simp only [ite_true, hs0, zero_mul, sub_eq_zero] at hj0
        have : w j₀ < 1 := by dsimp [w]; exact_mod_cast Int.fract_lt_one (v j₀)
        linarith
    · rw [isTerminalWPSPolytope_iff]; intro z hzP
      obtain ⟨w, hw0, hw1, hwx⟩ := (mem_convexHull_range_iff _ _).mp hzP
      by_cases hex : ∃ j₀ : Fin N, w j₀ = 1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hother : ∀ j ≠ j₀, w j = 0 := fun j hne' ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).mp
            (by linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)]) j
            (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ j⟩)
        refine Or.inr ⟨j₀, (isIntegralLattice_intCastMap (N - 1)).injective ?_⟩
        rw [← hwx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, one_smul,
          Finset.sum_eq_zero fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1, zero_smul],
          add_zero]; rfl
      · left; push Not at hex
        have hw_lt : ∀ j, w j < 1 := fun j ↦
          lt_of_le_of_ne (hw1 ▸ Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)) (hex j)
        obtain ⟨u, hu⟩ := hK.surjective_transpose_mulVecLin ha z
        have hu_eq : ∑ i : Fin N, (u i : ℝ) • wpsRayVec K i = intCastMap (N - 1) z := by
          ext c; simpa [Finset.sum_apply, Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct] using
            congrArg (Int.cast : ℤ → ℝ) (congrFun hu c)
        obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha fun i ↦ w i - (u i : ℝ)).mp (by
          simp_rw [← wpsRayVec_eq_cast, sub_smul, Finset.sum_sub_distrib, hwx, hu_eq, sub_self])
        let n : ℤ := 1 - ∑ i : Fin N, u i
        have hsS : s * (S : ℝ) = (n : ℝ) := by
          have h1 : (1 : ℝ) - ∑ i : Fin N, (u i : ℝ) = s * (S : ℝ) := by
            rw [← hw1, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hs i,
              ← Finset.mul_sum, hSaR]
          dsimp [n]; push_cast; linarith
        have hSZ : (0 : ℤ) < (S : ℤ) := Int.natCast_pos.mpr (by omega)
        let k : ℕ := (n % (S : ℤ)).toNat; let q : ℤ := n / (S : ℤ)
        have hk_lt : k < S := by
          exact_mod_cast (by dsimp [k]; rw [Int.toNat_of_nonneg (Int.emod_nonneg n hSZ.ne')]
                             exact Int.emod_lt_of_pos n hSZ : (k : ℤ) < (S : ℤ))
        have hs_eq : s = (k : ℝ) / (S : ℝ) + (q : ℝ) := by
          have hmodR : (k : ℝ) + (S : ℝ) * (q : ℝ) = (n : ℝ) := by
            exact_mod_cast (by dsimp [k, q]; rw [Int.toNat_of_nonneg (Int.emod_nonneg n hSZ.ne')]
                               exact Int.emod_add_mul_ediv n (S : ℤ) : (k : ℤ) + (S : ℤ) * q = n)
          rw [(eq_div_iff hSR).mpr hsS, ← hmodR, add_div, mul_div_cancel_left₀ _ hSR]
        let u' : Fin N → ℤ := fun i ↦ u i + q * (a i : ℤ)
        let vQ : Fin N → ℚ := fun i ↦ (k * a i : ℚ) / (S : ℚ)
        have hw_fract : ∀ i : Fin N, w i = ((Int.fract (vQ i) : ℚ) : ℝ) := fun i ↦ by
          have hwi : w i = (u' i : ℝ) + (vQ i : ℝ) := by
            have := hs i; rw [hs_eq] at this; dsimp [u', vQ]; push_cast; ring_nf at this ⊢; linarith
          have hfl : ⌊vQ i⌋ = -(u' i) := Int.floor_eq_iff.mpr
            ⟨by simpa using (show (-(u' i) : ℚ) ≤ vQ i by
                exact_mod_cast (by linarith [hw0 i, hwi] : (-(u' i) : ℝ) ≤ (vQ i : ℝ))),
             by simpa using (show vQ i < (-(u' i) : ℚ) + 1 by
                exact_mod_cast (by linarith [hw_lt i, hwi] : (vQ i : ℝ) < (-(u' i) : ℝ) + 1))⟩
          rw [Int.fract, hfl, hwi]; push_cast; ring
        have hsum_q : ∑ i : Fin N, Int.fract (vQ i) = 1 := by
          exact_mod_cast (by rw [Rat.cast_sum]
                             exact (Finset.sum_congr rfl fun i _ ↦ (hw_fract i).symm).trans hw1 :
            ((∑ i : Fin N, Int.fract (vQ i) : ℚ) : ℝ) = 1)
        have hk1 : k = 1 := by
          by_contra hk_ne1; have hk0 : k ≠ 0 := fun h0 ↦ by simp [vQ, h0] at hsum_q
          by_cases hk_last : k = S - 1
          · have hsum_last : ∑ i : Fin N, Int.fract (vQ i) = (N : ℚ) - 1 := by
              have hterm : ∀ i : Fin N, Int.fract (vQ i) = 1 - (a i : ℚ) / (S : ℚ) := fun i ↦ by
                have hsub := fract_nat_sub_mul_div (b := a i) (by omega) (by omega : 1 ≤ S) (by
                  rw [Nat.cast_one, one_mul, hfr1 i]
                  exact div_pos (Nat.cast_pos.mpr (ha.2.1 i)) (Nat.cast_pos.mpr (by omega)))
                rw [Nat.cast_one, one_mul, hfr1 i] at hsub; simpa [vQ, hk_last] using hsub
              simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, hSaQ, div_self hSQ]; simp
            have hN2 : N = 2 := by exact_mod_cast (by linarith [hsum_last] : (N : ℚ) = 2)
            subst hN2
            have ha0 : a 0 = 1 := by
              simpa [show Finset.univ.erase (1 : Fin 2) = {0} by decide] using ha.2.2 1
            have ha1 : a 1 = 1 := by
              simpa [show Finset.univ.erase (0 : Fin 2) = {1} by decide] using ha.2.2 0
            have : S = 2 := by dsimp [S]; rw [wpsSum_def, Fin.sum_univ_two, ha0, ha1]
            omega
          · exact hne k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hsum_q
        refine (isIntegralLattice_intCastMap (N - 1)).injective (by
          rw [map_zero, ← hwx, show ∑ i : Fin N, w i • wpsRayVec K i =
              (1 / (S : ℝ)) • ∑ i : Fin N, (a i : ℝ) • wpsRayVec K i by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_smul, hw_fract i]; dsimp [vQ]
              rw [hk1, Nat.cast_one, one_mul, hfr1 i]; push_cast; congr 1; ring,
            sum_wps_weight_smul_rayVec hK, smul_zero])
  rw [hkey]
  refine ⟨fun hne k hk ↦ ?_, fun h k hk h1 ↦ by
    obtain ⟨m, hm2, _, hmeq⟩ := h k hk
    have hm1 : m = 1 := by exact_mod_cast (h1 ▸ hmeq).symm
    omega⟩
  obtain ⟨m, hm_le, hm_eq⟩ := wps_fract_sum_eq_nat ha k; rw [Finset.mem_Icc] at hk
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hm_eq
    have := Nat.le_of_dvd (by omega) (wps_dvd_of_forall_fract_zero ha fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Int.fract_nonneg _).mp hm_eq i
        (Finset.mem_univ _))
    omega
  have hm_ne1 : m ≠ 1 := fun h1 ↦ hne k (Finset.mem_Icc.mpr hk) (by rw [hm_eq, h1, Nat.cast_one])
  have hm_ne_top : m ≠ N - 1 := fun htop ↦ by
    have hpos_i : ∀ i : Fin N, 0 < Int.fract ((k * a i : ℚ) / (S : ℚ)) := fun i ↦
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm fun hi0 ↦ by
        obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin N)).card by
          rw [Finset.card_univ, Fintype.card_fin]; exact ha.1) i
        have hlt : ∑ r : Fin N, Int.fract ((k * a r : ℚ) / (S : ℚ)) < ((N - 1 : ℕ) : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
          exact (Finset.sum_lt_sum_of_nonempty ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
            fun _ _ ↦ Int.fract_lt_one _).trans_eq (by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one])
        rw [hm_eq, htop] at hlt; exact lt_irrefl _ hlt)
    refine hne (S - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
    rw [Finset.sum_congr rfl fun i _ ↦
        fract_nat_sub_mul_div (b := a i) (by omega) (by omega : k ≤ S) (hpos_i i),
      Finset.sum_sub_distrib, hm_eq, htop]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by have := ha.1; omega : 1 ≤ N), Nat.cast_one]; ring
  exact ⟨m, by omega, by omega, hm_eq⟩

end WeightedProjectiveSpace

/-! ### 3. Products of weighted projective spaces -/

section ProductsOfWPS

variable {N M : ℕ}

/-- The block-diagonal `2 × (N + M)` weight matrix of `ℙ(a₁, ..., a_N) × ℙ(b₁, ..., b_M)`. -/
def blockDiagWeight (a : Fin N → ℕ) (b : Fin M → ℕ) : Matrix (Fin 2) (Fin (N + M)) ℤ :=
  Matrix.of fun r k ↦
    Fin.addCases (fun i ↦ if r = 0 then (a i : ℤ) else 0)
      (fun j ↦ if r = 1 then (b j : ℤ) else 0) k

@[simp] theorem blockDiagWeight_zero_castAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (i : Fin N) :
    blockDiagWeight a b 0 (Fin.castAdd M i) = (a i : ℤ) := by simp [blockDiagWeight]
@[simp] theorem blockDiagWeight_one_castAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (i : Fin N) :
    blockDiagWeight a b 1 (Fin.castAdd M i) = 0 := by simp [blockDiagWeight]
@[simp] theorem blockDiagWeight_zero_natAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (j : Fin M) :
    blockDiagWeight a b 0 (Fin.natAdd N j) = 0 := by simp [blockDiagWeight]
@[simp] theorem blockDiagWeight_one_natAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (j : Fin M) :
    blockDiagWeight a b 1 (Fin.natAdd N j) = (b j : ℤ) := by simp [blockDiagWeight]
@[simp] theorem sumA_blockDiagWeight (a : Fin N → ℕ) (b : Fin M → ℕ) :
    sumA (blockDiagWeight a b) = (wpsSum a : ℤ) := by
  rw [sumA_def, wpsSum_def, Fin.sum_univ_add]; simp
@[simp] theorem sumB_blockDiagWeight (a : Fin N → ℕ) (b : Fin M → ℕ) :
    sumB (blockDiagWeight a b) = (wpsSum b : ℤ) := by
  rw [sumB_def, wpsSum_def, Fin.sum_univ_add]; simp
@[simp] theorem detColSum_blockDiagWeight_castAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (i : Fin N) :
    detColSum (blockDiagWeight a b) (Fin.castAdd M i) = (a i : ℤ) * (wpsSum b : ℤ) := by
  rw [detColSum_def]; simp
@[simp] theorem detColSum_blockDiagWeight_natAdd (a : Fin N → ℕ) (b : Fin M → ℕ) (j : Fin M) :
    detColSum (blockDiagWeight a b) (Fin.natAdd N j) = -((b j : ℤ) * (wpsSum a : ℤ)) := by
  rw [detColSum_def]; simp

/-- The block-diagonal `(N + M) × (N + M - 2)` integer kernel basis built from `K₁` and `K₂`. -/
def blockDiagKernel (K₁ : Matrix (Fin N) (Fin (N - 1)) ℤ)
    (K₂ : Matrix (Fin M) (Fin (M - 1)) ℤ) : Matrix (Fin (N + M)) (Fin (N + M - 2)) ℤ :=
  Matrix.of fun r c ↦
    Fin.addCases (fun i ↦ if h : c.1 < N - 1 then K₁ i ⟨c.1, h⟩ else 0)
      (fun j ↦ if c.1 < N - 1 then 0
        else if h : c.1 - (N - 1) < M - 1 then K₂ j ⟨c.1 - (N - 1), h⟩ else 0) r

private theorem castAdd_ne_natAdd (i : Fin N) (j : Fin M) : Fin.castAdd M i ≠ Fin.natAdd N j :=
  fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

variable {a : Fin N → ℕ} {b : Fin M → ℕ}
  {K₁ : Matrix (Fin N) (Fin (N - 1)) ℤ} {K₂ : Matrix (Fin M) (Fin (M - 1)) ℤ}

/-- The positive side `s_+` of `blockDiagWeight a b` is the left block `Fin.castAdd M '' univ`. -/
theorem sPos_blockDiagWeight (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b) :
    sPos (blockDiagWeight a b) = Finset.univ.image (Fin.castAdd M) := by
  classical
  have hSa : (0 : ℤ) < wpsSum a := Int.natCast_pos.mpr (by have := ha.two_le_wpsSum; omega)
  have hSb : (0 : ℤ) < wpsSum b := Int.natCast_pos.mpr (by have := hb.two_le_wpsSum; omega)
  ext k; refine Fin.addCases (fun i ↦ by simp [mem_sPos, mul_pos (Int.natCast_pos.mpr (ha.2.1 i))
    hSb]) (fun j ↦ by
      simp only [mem_sPos, detColSum_blockDiagWeight_natAdd, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ absurd h (not_lt.mpr (neg_lt_zero.mpr
          (mul_pos (Int.natCast_pos.mpr (hb.2.1 j)) hSa)).le),
        fun ⟨i, hi⟩ ↦ absurd hi (castAdd_ne_natAdd i j)⟩) k

/-- The negative side `s_-` of `blockDiagWeight a b` is the right block `Fin.natAdd N '' univ`. -/
theorem sNeg_blockDiagWeight (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b) :
    sNeg (blockDiagWeight a b) = Finset.univ.image (Fin.natAdd N) := by
  classical
  have hSa : (0 : ℤ) < wpsSum a := Int.natCast_pos.mpr (by have := ha.two_le_wpsSum; omega)
  have hSb : (0 : ℤ) < wpsSum b := Int.natCast_pos.mpr (by have := hb.two_le_wpsSum; omega)
  ext k; refine Fin.addCases (fun i ↦ by
      simp only [mem_sNeg, detColSum_blockDiagWeight_castAdd, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ absurd h (not_lt.mpr (mul_pos (Int.natCast_pos.mpr (ha.2.1 i)) hSb).le),
        fun ⟨j, hj⟩ ↦ absurd hj.symm (castAdd_ne_natAdd i j)⟩)
    (fun j ↦ by simp [mem_sNeg, mul_pos (Int.natCast_pos.mpr (hb.2.1 j)) hSa]) k

/-- Any pair of well-formed WPS weight tuples yields an admissible Picard-rank-two weight matrix. -/
theorem isAdmissibleWeight_blockDiagWeight (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b) :
    IsAdmissibleWeight (blockDiagWeight a b) := by
  classical
  have hSa : (0 : ℤ) < wpsSum a := Int.natCast_pos.mpr (by have := ha.two_le_wpsSum; omega)
  have hSb : (0 : ℤ) < wpsSum b := Int.natCast_pos.mpr (by have := hb.two_le_wpsSum; omega)
  refine ⟨(hasStrictlyConvexColumns_iff _).mpr ⟨1, 1, fun k ↦ Fin.addCases
      (fun i ↦ by simpa using Nat.cast_pos (α := ℝ).mpr (ha.2.1 i))
      (fun j ↦ by simpa using Nat.cast_pos (α := ℝ).mpr (hb.2.1 j)) k⟩,
    (isSimplicialWeight_iff _).mpr fun k ↦ Fin.addCases
      (fun i ↦ by rw [detColSum_blockDiagWeight_castAdd]
                  exact (mul_pos (Int.natCast_pos.mpr (ha.2.1 i)) hSb).ne')
      (fun j ↦ by rw [detColSum_blockDiagWeight_natAdd]
                  exact (neg_lt_zero.mpr (mul_pos (Int.natCast_pos.mpr (hb.2.1 j)) hSa)).ne) k,
    by rw [hasPicardRankTwo_iff, sPos_blockDiagWeight ha hb, sNeg_blockDiagWeight ha hb,
        Finset.card_image_of_injective _ (Fin.castAdd_injective N M),
        Finset.card_image_of_injective _ (Fin.natAdd_injective M N),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; exact ⟨ha.1, hb.1⟩,
    ?_⟩
  rw [isWellFormedWeight_def]; intro k
  set g := (Finset.univ.filter fun p : Fin (N + M) × Fin (N + M) ↦ p.1 ≠ k ∧ p.2 ≠ k).gcd
    fun p ↦ (minor2 (blockDiagWeight a b) p.1 p.2).natAbs
  have hprod : ∀ {s : Finset (Fin N)} {t : Finset (Fin M)}, s.gcd a = 1 → t.gcd b = 1 →
      (∀ i ∈ s, Fin.castAdd M i ≠ k) → (∀ j ∈ t, Fin.natAdd N j ≠ k) → (g : ℤ) ∣ 1 := by
    intro s t hs ht hsk htk
    obtain ⟨ca, hca⟩ := (finset_nat_gcd_eq_one_iff s a).mp hs
    obtain ⟨cb, hcb⟩ := (finset_nat_gcd_eq_one_iff t b).mp ht
    have h1 : (1 : ℤ) = ∑ i ∈ s, ∑ j ∈ t, (ca i * cb j) * ((a i : ℤ) * (b j : ℤ)) := by
      have hp : (1 : ℤ) = (∑ i ∈ s, ca i * (a i : ℤ)) * (∑ j ∈ t, cb j * (b j : ℤ)) := by
        rw [hca, hcb, mul_one]
      rw [hp, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact h1 ▸ Finset.dvd_sum fun i hi ↦ Finset.dvd_sum fun j hj ↦ by
      have hp : (Fin.castAdd M i, Fin.natAdd N j) ∈ Finset.univ.filter
          (fun p : Fin (N + M) × Fin (N + M) ↦ p.1 ≠ k ∧ p.2 ≠ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk i hi, htk j hj⟩
      have hmin : minor2 (blockDiagWeight a b) (Fin.castAdd M i) (Fin.natAdd N j) =
          (a i : ℤ) * (b j : ℤ) := by rw [minor2_def]; simp
      exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (hmin ▸ Finset.gcd_dvd hp)) _
  have hg1 : (g : ℤ) ∣ 1 := by
    rcases (Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) k :
        (∃ i₀, k = Fin.castAdd M i₀) ∨ ∃ j₀, k = Fin.natAdd N j₀) with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
    · exact hprod (ha.2.2 i₀) hb.gcd_eq_one
        (fun i hi h ↦ (Finset.mem_erase.mp hi).1 (Fin.castAdd_injective N M h))
        (fun j _ ↦ (castAdd_ne_natAdd i₀ j).symm)
    · exact hprod ha.gcd_eq_one (hb.2.2 j₀) (fun i _ ↦ castAdd_ne_natAdd i j₀)
        (fun j hj h ↦ (Finset.mem_erase.mp hj).1 (Fin.natAdd_injective M N h))
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hg1))

private def splitFunEquiv (R : Type*) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (Fin (N + M - 2) → R) ≃ (Fin (N - 1) → R) × (Fin (M - 1) → R) where
  toFun v := (fun c₁ ↦ v ⟨c₁.1, by omega⟩, fun c₂ ↦ v ⟨N - 1 + c₂.1, by omega⟩)
  invFun p c := if h : c.1 < N - 1 then p.1 ⟨c.1, h⟩ else p.2 ⟨c.1 - (N - 1), by omega⟩
  left_inv v := by
    ext c; by_cases h : c.1 < N - 1
    · simp [h]
    · simp only [h, dite_false]; exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (by ext c₁; simp [c₁.2]) (by
    ext c₂; simp only [show ¬ (N - 1 + c₂.1 < N - 1) by omega, dite_false]
    exact congrArg p.2 (Fin.ext (by dsimp; omega)))

private def splitAddEquiv (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (Fin (N + M - 2) → ℤ) ≃+ (Fin (N - 1) → ℤ) × (Fin (M - 1) → ℤ) :=
  { splitFunEquiv ℤ hN hM with map_add' := fun _ _ ↦ rfl }
private def splitLinearEquiv (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (Fin (N + M - 2) → ℝ) ≃ₗ[ℝ] (Fin (N - 1) → ℝ) × (Fin (M - 1) → ℝ) :=
  { splitFunEquiv ℝ hN hM with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem splitLinearEquiv_map_lattice (hN : 1 ≤ N) (hM : 1 ≤ M) (v : Fin (N + M - 2) → ℤ) :
    splitLinearEquiv hN hM (intCastMap (N + M - 2) v) =
      ((intCastMap (N - 1)).prodMap (intCastMap (M - 1))) (splitAddEquiv hN hM v) := by
  apply Prod.ext <;> ext c <;> simp [splitLinearEquiv, splitAddEquiv, splitFunEquiv]

private theorem splitAddEquiv_blockDiagKernel_castAdd (hN : 1 ≤ N) (hM : 1 ≤ M) (i : Fin N) :
    splitAddEquiv hN hM (blockDiagKernel K₁ K₂ (Fin.castAdd M i)) = (K₁ i, 0) :=
  Prod.ext (by ext c₁; simp [splitAddEquiv, splitFunEquiv, blockDiagKernel])
    (by ext c₂; simp [splitAddEquiv, splitFunEquiv, blockDiagKernel])

private theorem splitAddEquiv_blockDiagKernel_natAdd (hN : 1 ≤ N) (hM : 1 ≤ M) (j : Fin M) :
    splitAddEquiv hN hM (blockDiagKernel K₁ K₂ (Fin.natAdd N j)) = (0, K₂ j) :=
  Prod.ext (by ext c₁; simp [splitAddEquiv, splitFunEquiv, blockDiagKernel]) (by
    ext c₂; simp only [splitAddEquiv, splitFunEquiv, blockDiagKernel, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, Matrix.of_apply, Fin.addCases_right,
      show ¬ (N - 1 + c₂.1 < N - 1) by omega, ite_false,
      show N - 1 + c₂.1 - (N - 1) < M - 1 by omega, dite_true]
    exact congrArg (K₂ j) (Fin.ext (by dsimp; omega)))

private theorem splitLinearEquiv_rayVec_castAdd (hN : 1 ≤ N) (hM : 1 ≤ M) (i : Fin N) :
    splitLinearEquiv hN hM (rayVec (blockDiagKernel K₁ K₂) (Fin.castAdd M i)) =
      (wpsRayVec K₁ i, 0) := by
  have h := splitLinearEquiv_map_lattice hN hM (blockDiagKernel K₁ K₂ (Fin.castAdd M i))
  have hr : rayVec (blockDiagKernel K₁ K₂) (Fin.castAdd M i) =
      intCastMap (N + M - 2) (blockDiagKernel K₁ K₂ (Fin.castAdd M i)) := by
    ext c; rw [rayVec_apply, intCastMap_apply]
  rw [splitAddEquiv_blockDiagKernel_castAdd] at h; rw [hr, h]; apply Prod.ext <;> ext c <;> simp

private theorem splitLinearEquiv_rayVec_natAdd (hN : 1 ≤ N) (hM : 1 ≤ M) (j : Fin M) :
    splitLinearEquiv hN hM (rayVec (blockDiagKernel K₁ K₂) (Fin.natAdd N j)) =
      (0, wpsRayVec K₂ j) := by
  have h := splitLinearEquiv_map_lattice hN hM (blockDiagKernel K₁ K₂ (Fin.natAdd N j))
  have hr : rayVec (blockDiagKernel K₁ K₂) (Fin.natAdd N j) =
      intCastMap (N + M - 2) (blockDiagKernel K₁ K₂ (Fin.natAdd N j)) := by
    ext c; rw [rayVec_apply, intCastMap_apply]
  rw [splitAddEquiv_blockDiagKernel_natAdd] at h; rw [hr, h]; apply Prod.ext <;> ext c <;> simp

private theorem blockDiagKernel_mulVec_split (hN : 1 ≤ N) (hM : 1 ≤ M) (v : Fin (N + M - 2) → ℤ) :
    (∀ i : Fin N, (blockDiagKernel K₁ K₂).mulVec v (Fin.castAdd M i) =
        K₁.mulVec (splitAddEquiv hN hM v).1 i) ∧
    (∀ j : Fin M, (blockDiagKernel K₁ K₂).mulVec v (Fin.natAdd N j) =
        K₂.mulVec (splitAddEquiv hN hM v).2 j) := by
  let e : Fin (N + M - 2) ≃ Fin ((N - 1) + (M - 1)) := finCongr (by omega)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    (simp only [Matrix.mulVec, dotProduct]; rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add])
  · conv_lhs => rhs; rw [Finset.sum_eq_zero (fun c₂ _ ↦ by simp [blockDiagKernel, e])]
    rw [add_zero]; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    simp only [blockDiagKernel, Matrix.of_apply, Fin.addCases_left,
      show (e.symm (Fin.castAdd (M - 1) c₁)).1 < N - 1 by simp [e], dite_true,
      splitAddEquiv, splitFunEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    exact congrArg₂ (· * ·) (congrArg (K₁ i) (Fin.ext (by simp [e])))
      (congrArg v (Fin.ext (by simp [e])))
  · conv_lhs => lhs; rw [Finset.sum_eq_zero (fun c₁ _ ↦ by simp [blockDiagKernel, e])]
    rw [zero_add]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    simp only [blockDiagKernel, Matrix.of_apply, Fin.addCases_right,
      show ¬ (e.symm (Fin.natAdd (N - 1) c₂)).1 < N - 1 by simp [e], ite_false,
      show (e.symm (Fin.natAdd (N - 1) c₂)).1 - (N - 1) < M - 1 by simp [e], dite_true,
      splitAddEquiv, splitFunEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    exact congrArg₂ (· * ·) (congrArg (K₂ j) (Fin.ext (by simp [e])))
      (congrArg v (Fin.ext (by simp [e])))

/-- `blockDiagKernel K₁ K₂` is an integral kernel basis for `blockDiagWeight a b`. -/
theorem isKernelBasis_blockDiagKernel (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b)
    (hK₁ : IsWPSKernelBasis a K₁) (hK₂ : IsWPSKernelBasis b K₂) :
    IsKernelBasis (blockDiagWeight a b) (blockDiagKernel K₁ K₂) := by
  have hN : 1 ≤ N := by have := ha.1; omega
  have hM : 1 ≤ M := by have := hb.1; omega
  have hsp := blockDiagKernel_mulVec_split (K₁ := K₁) (K₂ := K₂) hN hM
  have hW0 : ∀ y, (blockDiagWeight a b).mulVecLin y 0 = wpsRowLin a (y ∘ Fin.castAdd M) :=
    fun y ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have hW1 : ∀ y, (blockDiagWeight a b).mulVecLin y 1 = wpsRowLin b (y ∘ Fin.natAdd N) :=
    fun y ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  rw [isKernelBasis_iff]; constructor
  · intro v₁ v₂ hv
    refine (splitAddEquiv hN hM).injective (Prod.ext (hK₁.injective ?_) (hK₂.injective ?_))
    · ext i; change K₁.mulVec _ i = K₁.mulVec _ i
      rw [← (hsp v₁).1 i, ← (hsp v₂).1 i]; exact congrFun hv (Fin.castAdd M i)
    · ext j; change K₂.mulVec _ j = K₂.mulVec _ j
      rw [← (hsp v₁).2 j, ← (hsp v₂).2 j]; exact congrFun hv (Fin.natAdd N j)
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨v, rfl⟩; ext r; fin_cases r
      · change (blockDiagWeight a b).mulVecLin _ 0 = 0
        rw [hW0, show ((blockDiagKernel K₁ K₂).mulVecLin v ∘ Fin.castAdd M) =
          K₁.mulVecLin (splitAddEquiv hN hM v).1 by ext i; exact (hsp v).1 i]
        exact LinearMap.mem_ker.mp (hK₁.range_eq_ker ▸ (⟨_, rfl⟩ : _ ∈ LinearMap.range _))
      · change (blockDiagWeight a b).mulVecLin _ 1 = 0
        rw [hW1, show ((blockDiagKernel K₁ K₂).mulVecLin v ∘ Fin.natAdd N) =
          K₂.mulVecLin (splitAddEquiv hN hM v).2 by ext j; exact (hsp v).2 j]
        exact LinearMap.mem_ker.mp (hK₂.range_eq_ker ▸ (⟨_, rfl⟩ : _ ∈ LinearMap.range _))
    · intro hx
      obtain ⟨v₁, hv₁⟩ : (x ∘ Fin.castAdd M) ∈ LinearMap.range K₁.mulVecLin := by
        rw [hK₁.range_eq_ker, LinearMap.mem_ker, ← hW0 x]; exact congrFun hx 0
      obtain ⟨v₂, hv₂⟩ : (x ∘ Fin.natAdd N) ∈ LinearMap.range K₂.mulVecLin := by
        rw [hK₂.range_eq_ker, LinearMap.mem_ker, ← hW1 x]; exact congrFun hx 1
      refine ⟨(splitAddEquiv hN hM).symm (v₁, v₂), ?_⟩
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change (blockDiagKernel K₁ K₂).mulVec _ (Fin.castAdd M i) = _
        rw [(hsp _).1 i, AddEquiv.apply_symm_apply]; exact congrFun hv₁ i
      · change (blockDiagKernel K₁ K₂).mulVec _ (Fin.natAdd N j) = _
        rw [(hsp _).2 j, AddEquiv.apply_symm_apply]; exact congrFun hv₂ j

private theorem map_galeCone_blockDiagKernel (hN : 1 ≤ N) (hM : 1 ≤ M) (I : Finset (Fin (N + M))) :
    PointedCone.map (splitLinearEquiv hN hM).toLinearMap (galeCone (blockDiagKernel K₁ K₂) I) =
      (wpsCone K₁ (Finset.univ.filter fun i ↦ Fin.castAdd M i ∈ I)).prod
        (wpsCone K₂ (Finset.univ.filter fun j ↦ Fin.natAdd N j ∈ I)) := by
  classical
  rw [galeCone_def, wpsCone_def, wpsCone_def]
  change Submodule.map ((splitLinearEquiv hN hM).toLinearMap.restrictScalars (Nonneg ℝ))
      (Submodule.span (Nonneg ℝ) (rayVec (blockDiagKernel K₁ K₂) '' (I : Set (Fin (N + M))))) = _
  rw [Submodule.map_span, ← LinearMap.span_inl_union_inr]; congr 1; ext p
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_union, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, LinearMap.inl_apply, LinearMap.inr_apply]
  constructor
  · rintro ⟨_, ⟨k, hkI, rfl⟩, rfl⟩; revert hkI
    refine Fin.addCases (fun i hi ↦ Or.inl ⟨wpsRayVec K₁ i,
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩,
        (splitLinearEquiv_rayVec_castAdd (K₁ := K₁) (K₂ := K₂) hN hM i).symm⟩)
      (fun j hj ↦ Or.inr ⟨wpsRayVec K₂ j, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩,
        (splitLinearEquiv_rayVec_natAdd (K₁ := K₁) (K₂ := K₂) hN hM j).symm⟩) k
  · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨Fin.castAdd M i, (Finset.mem_filter.mp hi).2, rfl⟩,
        splitLinearEquiv_rayVec_castAdd hN hM i⟩
    · exact ⟨_, ⟨Fin.natAdd N j, (Finset.mem_filter.mp hj).2, rfl⟩,
        splitLinearEquiv_rayVec_natAdd hN hM j⟩

/-- Canonical `TauCeti.Toric.FanEquiv` identifying `galeDualFan` of `blockDiagWeight a b` with
`(wpsFan ha hK₁).prod (wpsFan hb hK₂)`. -/
noncomputable def galeDualFan_blockDiagWeight_equiv_prod (ha : IsWellFormedWPS a)
    (hb : IsWellFormedWPS b) (hK₁ : IsWPSKernelBasis a K₁) (hK₂ : IsWPSKernelBasis b K₂) :
    TauCeti.Toric.FanEquiv
      (galeDualFan (isAdmissibleWeight_blockDiagWeight ha hb)
        (isKernelBasis_blockDiagKernel ha hb hK₁ hK₂))
      ((wpsFan ha hK₁).prod (wpsFan hb hK₂)) := by
  classical
  have hN : 1 ≤ N := by have := ha.1; omega
  have hM : 1 ≤ M := by have := hb.1; omega
  let hW := isAdmissibleWeight_blockDiagWeight ha hb; let eR := splitLinearEquiv hN hM
  refine ⟨splitAddEquiv hN hM, eR, splitLinearEquiv_map_lattice hN hM, fun σ ↦ ?_⟩
  rw [TauCeti.Toric.Fan.mem_prod_cones, mem_galeDualFan_cones]; constructor
  · rintro ⟨σ₁, hσ₁, σ₂, hσ₂, hmap⟩
    obtain ⟨I₁, hI₁, rfl⟩ := (mem_wpsFan_cones ha hK₁ σ₁).mp hσ₁
    obtain ⟨I₂, hI₂, rfl⟩ := (mem_wpsFan_cones hb hK₂ σ₂).mp hσ₂
    let I : Finset (Fin (N + M)) := I₁.image (Fin.castAdd M) ∪ I₂.image (Fin.natAdd N)
    have hIl : (Finset.univ.filter fun i ↦ Fin.castAdd M i ∈ I) = I₁ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_union,
        Finset.mem_image]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h', he⟩ ↦ Fin.castAdd_injective N M he ▸ h')
        (fun ⟨j, _, he⟩ ↦ absurd he.symm (castAdd_ne_natAdd i j)), fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    have hIr : (Finset.univ.filter fun j ↦ Fin.natAdd N j ∈ I) = I₂ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_union,
        Finset.mem_image]
      exact ⟨fun h ↦ h.elim (fun ⟨i, _, he⟩ ↦ absurd he (castAdd_ne_natAdd i j))
        (fun ⟨_, h', he⟩ ↦ Fin.natAdd_injective M N he ▸ h'), fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
    have hback := congrArg (PointedCone.map eR.symm.toLinearMap) (show PointedCone.map
        eR.toLinearMap σ = PointedCone.map eR.toLinearMap (galeCone (blockDiagKernel K₁ K₂) I) by
      change _ = PointedCone.map (splitLinearEquiv hN hM).toLinearMap _
      rw [map_galeCone_blockDiagKernel hN hM I, hIl, hIr, hmap])
    simp only [PointedCone.map_map, LinearEquiv.symm_comp, PointedCone.map_id] at hback
    refine ⟨I, ?_, hback⟩
    rw [← isFanIndexSet_iff, isFanIndexSet_iff_not_subset hW, sPos_blockDiagWeight ha hb,
      sNeg_blockDiagWeight ha hb]
    exact ⟨fun hsub ↦ hI₁ (hIl ▸ Finset.eq_univ_iff_forall.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem _ (by simp))⟩),
      fun hsub ↦ hI₂ (hIr ▸ Finset.eq_univ_iff_forall.mpr fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem _ (by simp))⟩)⟩
  · rintro ⟨I, hI, rfl⟩
    rw [← isFanIndexSet_iff, isFanIndexSet_iff_not_subset hW, sPos_blockDiagWeight ha hb,
      sNeg_blockDiagWeight ha hb] at hI
    let I₁ := Finset.univ.filter fun i : Fin N ↦ Fin.castAdd M i ∈ I
    let I₂ := Finset.univ.filter fun j : Fin M ↦ Fin.natAdd N j ∈ I
    exact ⟨wpsCone K₁ I₁, ⟨I₁, fun hu ↦ hI.1 fun _ hk ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        exact (Finset.mem_filter.mp (hu ▸ Finset.mem_univ i : i ∈ I₁)).2, rfl⟩,
      wpsCone K₂ I₂, ⟨I₂, fun hu ↦ hI.2 fun _ hk ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
        exact (Finset.mem_filter.mp (hu ▸ Finset.mem_univ j : j ∈ I₂)).2, rfl⟩,
      map_galeCone_blockDiagKernel hN hM I⟩

private theorem sum_ge_one_of_eq_wpsRayVec (ha : IsWellFormedWPS a) (hK : IsWPSKernelBasis a K₁)
    {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i) {i₀ : Fin N}
    (hw : ∑ i : Fin N, w i • wpsRayVec K₁ i = wpsRayVec K₁ i₀) : 1 ≤ ∑ i : Fin N, w i := by
  classical
  obtain ⟨s, hs⟩ := (hK.sum_smul_row_eq_zero_iff ha fun i ↦ w i - if i = i₀ then 1 else 0).mp (by
    simp_rw [← wpsRayVec_eq_cast, sub_smul, Finset.sum_sub_distrib, hw]
    rw [show ∑ i : Fin N, (if i = i₀ then (1 : ℝ) else 0) • wpsRayVec K₁ i = wpsRayVec K₁ i₀ by
      simp, sub_self])
  obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin N)).card by
    rw [Finset.card_univ, Fintype.card_fin]; exact ha.1) i₀
  have hs0 : 0 ≤ s := by
    have hj := hs j; simp only [hji, ite_false, sub_zero] at hj
    nlinarith [hw0 j, Nat.cast_pos (α := ℝ).mpr (ha.2.1 j)]
  have hsum : (∑ i : Fin N, w i) - 1 = s * (wpsSum a : ℝ) := by
    rw [← show ∑ i : Fin N, (w i - if i = i₀ then 1 else 0) = (∑ i : Fin N, w i) - 1 by
      simp [Finset.sum_sub_distrib], Finset.sum_congr rfl fun i _ ↦ hs i, ← Finset.mul_sum,
      wpsSum_def]; push_cast; rfl
  nlinarith [Nat.cast_nonneg (α := ℝ) (wpsSum a)]

/-- Product terminality: `ℙ(a₁, ..., a_N) × ℙ(b₁, ..., b_M)` is terminal iff both factors are. -/
theorem isTerminalFan_blockDiagWeight_iff (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b)
    (hK₁ : IsWPSKernelBasis a K₁) (hK₂ : IsWPSKernelBasis b K₂) :
    IsTerminalFan (galeDualFan (isAdmissibleWeight_blockDiagWeight ha hb)
      (isKernelBasis_blockDiagKernel ha hb hK₁ hK₂)) ↔
      IsTerminalWPSPolytope K₁ ∧ IsTerminalWPSPolytope K₂ := by
  classical
  have hN : 1 ≤ N := by have := ha.1; omega
  have hM : 1 ≤ M := by have := hb.1; omega
  rw [isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope, isMostlyEmptyPolytope_iff,
    isTerminalWPSPolytope_iff, isTerminalWPSPolytope_iff]
  let eZ := splitAddEquiv hN hM
  have hmem_poly : ∀ (z : Fin (N + M - 2) → ℤ),
      intCastMap (N + M - 2) z ∈ fanPolytope (blockDiagKernel K₁ K₂) ↔
        ∃ (w₁ : Fin N → ℝ) (w₂ : Fin M → ℝ), (∀ i, 0 ≤ w₁ i) ∧ (∀ j, 0 ≤ w₂ j) ∧
          (∑ i : Fin N, w₁ i) + (∑ j : Fin M, w₂ j) = 1 ∧
          ∑ i : Fin N, w₁ i • wpsRayVec K₁ i = intCastMap (N - 1) (eZ z).1 ∧
          ∑ j : Fin M, w₂ j • wpsRayVec K₂ j = intCastMap (M - 1) (eZ z).2 := fun z ↦ by
    rw [fanPolytope_def, mem_convexHull_range_iff]
    refine ⟨fun ⟨w, hw0, hw1, hwx⟩ ↦ ?_, fun ⟨w₁, w₂, h10, h20, h12, hx1, hx2⟩ ↦ ?_⟩
    · have h := congrArg (splitLinearEquiv hN hM) hwx
      rw [map_sum, Fin.sum_univ_add, splitLinearEquiv_map_lattice] at h
      simp only [map_smul, splitLinearEquiv_rayVec_castAdd, splitLinearEquiv_rayVec_natAdd] at h
      exact ⟨fun i ↦ w (Fin.castAdd M i), fun j ↦ w (Fin.natAdd N j), fun _ ↦ hw0 _, fun _ ↦ hw0 _,
        by rwa [Fin.sum_univ_add] at hw1, by simpa [Prod.fst_sum, eZ] using congrArg Prod.fst h,
        by simpa [Prod.snd_sum, eZ] using congrArg Prod.snd h⟩
    · refine ⟨Fin.addCases w₁ w₂,
        fun k ↦ Fin.addCases (motive := fun k ↦ (0 : ℝ) ≤ Fin.addCases w₁ w₂ k)
          (fun i ↦ by simp [h10 i]) (fun j ↦ by simp [h20 j]) k,
        by rw [Fin.sum_univ_add]; simpa using h12, (splitLinearEquiv hN hM).injective ?_⟩
      rw [map_sum, Fin.sum_univ_add, splitLinearEquiv_map_lattice]
      simp only [Fin.addCases_left, Fin.addCases_right, map_smul,
        splitLinearEquiv_rayVec_castAdd, splitLinearEquiv_rayVec_natAdd]
      exact Prod.ext (by simpa [Prod.fst_sum, eZ] using hx1) (by simpa [Prod.snd_sum, eZ] using hx2)
  refine ⟨fun hP ↦ ⟨fun z₁ hz₁ ↦ ?_, fun z₂ hz₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ z hzP ↦ ?_⟩
  · obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := (mem_convexHull_range_iff _ _).mp hz₁
    have he1 : eZ (eZ.symm (z₁, 0)) = (z₁, 0) := eZ.apply_symm_apply _
    rcases hP (eZ.symm (z₁, 0)) ((hmem_poly _).mpr ⟨w₁, fun _ ↦ 0, hw₁0, fun _ ↦ le_rfl,
        by simp [hw₁1], by simpa [he1] using hw₁x, by simp [he1]⟩) with h0 | ⟨k, hk⟩
    · exact Or.inl (by simpa [he1] using congrArg (fun u ↦ (eZ u).1) h0)
    · rcases (Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) k :
          (∃ i, k = Fin.castAdd M i) ∨ ∃ j, k = Fin.natAdd N j) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine Or.inr ⟨i, ?_⟩
        simpa [he1, eZ, splitAddEquiv_blockDiagKernel_castAdd] using congrArg (fun u ↦ (eZ u).1) hk
      · refine Or.inl ?_
        simpa [he1, eZ, splitAddEquiv_blockDiagKernel_natAdd] using congrArg (fun u ↦ (eZ u).1) hk
  · obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := (mem_convexHull_range_iff _ _).mp hz₂
    have he2 : eZ (eZ.symm (0, z₂)) = (0, z₂) := eZ.apply_symm_apply _
    rcases hP (eZ.symm (0, z₂)) ((hmem_poly _).mpr ⟨fun _ ↦ 0, w₂, fun _ ↦ le_rfl, hw₂0,
        by simp [hw₂1], by simp [he2], by simpa [he2] using hw₂x⟩) with h0 | ⟨k, hk⟩
    · exact Or.inl (by simpa [he2] using congrArg (fun u ↦ (eZ u).2) h0)
    · rcases (Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) k :
          (∃ i, k = Fin.castAdd M i) ∨ ∃ j, k = Fin.natAdd N j) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine Or.inl ?_
        simpa [he2, eZ, splitAddEquiv_blockDiagKernel_castAdd] using congrArg (fun u ↦ (eZ u).2) hk
      · refine Or.inr ⟨j, ?_⟩
        simpa [he2, eZ, splitAddEquiv_blockDiagKernel_natAdd] using congrArg (fun u ↦ (eZ u).2) hk
  · obtain ⟨w₁, w₂, h10, h20, h12, hx1, hx2⟩ := (hmem_poly z).mp hzP
    have ht1 : ∑ i : Fin N, w₁ i ≤ 1 := by linarith [Finset.sum_nonneg (s := .univ) fun j _ ↦ h20 j]
    have ht2 : ∑ j : Fin M, w₂ j ≤ 1 := by linarith [Finset.sum_nonneg (s := .univ) fun i _ ↦ h10 i]
    rcases h₁ (eZ z).1 (hx1 ▸ mem_wpsPolytope_of_sub_sum ha hK₁ h10 ht1) with h1_0 | ⟨i, h1_i⟩ <;>
    rcases h₂ (eZ z).2 (hx2 ▸ mem_wpsPolytope_of_sub_sum hb hK₂ h20 ht2) with h2_0 | ⟨j, h2_j⟩
    · exact Or.inl (eZ.injective (by rw [map_zero]; exact Prod.ext h1_0 h2_0))
    · exact Or.inr ⟨Fin.natAdd N j, eZ.injective (by
        rw [splitAddEquiv_blockDiagKernel_natAdd]; exact Prod.ext h1_0 h2_j)⟩
    · exact Or.inr ⟨Fin.castAdd M i, eZ.injective (by
        rw [splitAddEquiv_blockDiagKernel_castAdd]; exact Prod.ext h1_i h2_0)⟩
    · exfalso; linarith [sum_ge_one_of_eq_wpsRayVec ha hK₁ h10 (h1_i ▸ hx1),
        sum_ge_one_of_eq_wpsRayVec hb hK₂ h20 (h2_j ▸ hx2)]

/-- Fan-level reformulation of product terminality. -/
theorem isTerminalFan_blockDiagWeight_iff_fans (ha : IsWellFormedWPS a) (hb : IsWellFormedWPS b)
    (hK₁ : IsWPSKernelBasis a K₁) (hK₂ : IsWPSKernelBasis b K₂) :
    IsTerminalFan (galeDualFan (isAdmissibleWeight_blockDiagWeight ha hb)
      (isKernelBasis_blockDiagKernel ha hb hK₁ hK₂)) ↔
      IsTerminalFan (wpsFan ha hK₁) ∧ IsTerminalFan (wpsFan hb hK₂) := by
  rw [isTerminalFan_blockDiagWeight_iff ha hb hK₁ hK₂,
    isTerminalFan_wpsFan_iff_isTerminalWPSPolytope ha hK₁,
    isTerminalFan_wpsFan_iff_isTerminalWPSPolytope hb hK₂]

end ProductsOfWPS

/-! ### 4. Concrete Appendix A and Appendix B examples -/

section ConcreteExamples

/-- Weights `(1, 1, 2)` of the singular weighted projective plane `ℙ(1, 1, 2)`. -/
def wps112Weights : Fin 3 → ℕ := ![1, 1, 2]
/-- Integral kernel basis for `ℙ(1, 1, 2)` whose chart `U_3` (`erase 2`) is `quadricCone`. -/
def wps112Kernel : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![1, 2], ![-1, -1]]

theorem isWellFormedWPS_112 : IsWellFormedWPS wps112Weights :=
  ⟨by decide, fun i ↦ by fin_cases i <;> decide, fun k ↦ by fin_cases k <;> decide⟩

theorem isWPSKernelBasis_112 : IsWPSKernelBasis wps112Weights wps112Kernel := by
  refine ⟨fun v₁ v₂ hv ↦ ?_, ?_⟩
  · have h0 : v₁ 0 = v₂ 0 := by
      simpa [wps112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h2 : -v₁ 0 + -v₁ 1 = -v₂ 0 + -v₂ 1 := by
      simpa [wps112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 2
    ext c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨v, hv⟩ ↦ by
        rw [← hv]; simp [wps112Weights, wps112Kernel, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two]; ring, fun hx ↦ ⟨![x 0, -x 0 - x 2], ?_⟩⟩
    have hrel : x 0 + x 1 + 2 * x 2 = 0 := by simpa [wps112Weights, Fin.sum_univ_three] using hx
    ext j; fin_cases j <;> simp [wps112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith

/-- `ℙ(1, 1, 2)` is not terminal (detected by Kasprzyk's criterion at `k = 2`). -/
theorem not_isTerminalWPSPolytope_112 : ¬ IsTerminalWPSPolytope wps112Kernel := by
  rw [isTerminalWPSPolytope_iff_kasprzyk isWellFormedWPS_112 isWPSKernelBasis_112]; intro h
  obtain ⟨m, hm2, hm1, _⟩ := h 2 (by rw [show wpsSum wps112Weights = 4 by decide]; decide); omega

private theorem intCastMap_eq_compLeft (d : ℕ) :
    intCastMap d = (Int.castAddHom ℝ).compLeft (Fin d) := by ext v k; simp [AddMonoidHom.compLeft]

/-- The chart cone `U_3` (`Finset.univ.erase 2`) of `ℙ(1, 1, 2)` equals `quadricCone`. -/
theorem wpsCone_112_erase_two :
    wpsCone wps112Kernel (Finset.univ.erase 2) = TauCeti.Toric.quadricCone := by
  rw [wpsCone_def, TauCeti.Toric.quadricCone_def]; congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
    Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨j, hj, rfl⟩; fin_cases j
    · exact Or.inl (by ext c; fin_cases c <;> simp [wps112Kernel])
    · exact Or.inr (by ext c; fin_cases c <;> simp [wps112Kernel])
    · exact absurd rfl hj
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by ext c; fin_cases c <;> simp [wps112Kernel]⟩
    · exact ⟨1, by decide, by ext c; fin_cases c <;> simp [wps112Kernel]⟩

/-- The singular chart cone `U_3` of `ℙ(1, 1, 2)` has cone multiplicity `2` (`ℂ² / μ₂`). -/
theorem coneMultiplicity_wps112_chart_two :
    TauCeti.Toric.coneMultiplicity (isIntegralLattice_intCastMap 2)
      ((wpsFan isWellFormedWPS_112 isWPSKernelBasis_112).isToricCone
        ((mem_wpsFan_cones isWellFormedWPS_112 isWPSKernelBasis_112 _).mpr
          ⟨Finset.univ.erase 2, by decide, rfl⟩)) = 2 := by
  have := intCastMap_eq_compLeft 2; have := wpsCone_112_erase_two
  convert TauCeti.Toric.coneMultiplicity_quadricCone

/-- The toric fan of `ℙ(1, 1, 2)` is not regular. -/
theorem not_isRegular_wpsFan_112 :
    ¬ (wpsFan isWellFormedWPS_112 isWPSKernelBasis_112).IsRegular := by
  rw [TauCeti.Toric.Fan.isRegular_iff_isSimplicial_and_coneMultiplicity_eq_one]; rintro ⟨_, hmult⟩
  have h1 := hmult _ ((mem_wpsFan_cones isWellFormedWPS_112 isWPSKernelBasis_112 _).mpr
    ⟨Finset.univ.erase 2, by decide, rfl⟩)
  have h2 := coneMultiplicity_wps112_chart_two
  change TauCeti.Toric.coneMultiplicity (isIntegralLattice_intCastMap 2) _ = 1 at h1; omega

/-- Weights `(1, 1, 1, 2)` of the non-smooth terminal threefold `ℙ(1, 1, 1, 2)`. -/
def wps1112Weights : Fin 4 → ℕ := ![1, 1, 1, 2]
/-- Explicit integral kernel basis for `ℙ(1, 1, 1, 2)`. -/
def wps1112Kernel : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, -2], ![0, 0, 1]]
theorem isWellFormedWPS_1112 : IsWellFormedWPS wps1112Weights :=
  ⟨by decide, fun i ↦ by fin_cases i <;> decide, fun k ↦ by fin_cases k <;> decide⟩

theorem isWPSKernelBasis_1112 : IsWPSKernelBasis wps1112Weights wps1112Kernel := by
  refine ⟨fun v₁ v₂ hv ↦ ?_, ?_⟩
  · ext c; fin_cases c
    · simpa [wps1112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
    · simpa [wps1112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
    · simpa [wps1112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 3
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨v, hv⟩ ↦ by
        rw [← hv]; simp [wps1112Weights, wps1112Kernel, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_three]; ring, fun hx ↦ ⟨![x 0, x 1, x 3], ?_⟩⟩
    have hrel : x 0 + x 1 + x 2 + 2 * x 3 = 0 := by
      simpa [wps1112Weights, Fin.sum_univ_four] using hx
    ext j; fin_cases j <;> simp [wps1112Kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith

/-- `ℙ(1, 1, 1, 2)` is a terminal weighted projective threefold (via Kasprzyk's criterion). -/
theorem isTerminalWPSPolytope_1112 : IsTerminalWPSPolytope wps1112Kernel := by
  rw [isTerminalWPSPolytope_iff_kasprzyk isWellFormedWPS_1112 isWPSKernelBasis_1112]
  have hS : wpsSum wps1112Weights = 5 := by decide
  intro k hk; rw [hS, Finset.mem_Icc] at hk; rcases hk with ⟨hk1, hk2⟩
  refine ⟨2, by decide, by decide, ?_⟩
  rw [hS, Fin.sum_univ_four]; interval_cases k <;> simp [wps1112Weights] <;> norm_num

/-- The singular Picard-rank-two sixfold `ℙ(1, 1, 1, 2) × ℙ(1, 1, 1, 2)` is terminal. -/
theorem isTerminalFan_wps1112_prod_wps1112 :
    IsTerminalFan (galeDualFan
      (isAdmissibleWeight_blockDiagWeight isWellFormedWPS_1112 isWellFormedWPS_1112)
      (isKernelBasis_blockDiagKernel isWellFormedWPS_1112 isWellFormedWPS_1112
        isWPSKernelBasis_1112 isWPSKernelBasis_1112)) :=
  (isTerminalFan_blockDiagWeight_iff isWellFormedWPS_1112 isWellFormedWPS_1112
    isWPSKernelBasis_1112 isWPSKernelBasis_1112).mpr
    ⟨isTerminalWPSPolytope_1112, isTerminalWPSPolytope_1112⟩

/-- The computable terminality test returns `true` on `ℙ(1, 1, 1, 2) × ℙ(1, 1, 1, 2)`. -/
theorem testTerminality_wps1112_prod_wps1112 :
    testTerminality (blockDiagWeight wps1112Weights wps1112Weights) = true :=
  (testTerminality_eq_true_iff_isTerminalFan
    (isAdmissibleWeight_blockDiagWeight isWellFormedWPS_1112 isWellFormedWPS_1112)
    (isKernelBasis_blockDiagKernel isWellFormedWPS_1112 isWellFormedWPS_1112
      isWPSKernelBasis_1112 isWPSKernelBasis_1112)).mpr isTerminalFan_wps1112_prod_wps1112

end ConcreteExamples

end Papers.arxiv_2310_20458
