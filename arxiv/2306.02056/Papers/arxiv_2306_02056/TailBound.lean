module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.ShiftMarker
public import Papers.arxiv_2306_02056.BorelUniformizer

/-!
# Tail-Equivalence Bounds: Claim 4.4 and Lemma 4.3

This module formalizes the core metric and combinatorial estimates from Section 4 of
Petr Naryshkin and Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary
actions of hyperbolic groups* (`arXiv:2306.02056`), under standard Lean axioms inside
`namespace Papers.«arxiv-2306.02056»`:

1. **Coarse Lipschitz upper bound (Claim 4.4, `\label{claim:bound}`)**:
   `edist_schreierGraph_le_shiftFunctionalGraph` and
   `pathEDist_schreierGraph_le_shiftFunctionalGraph` prove
   $\rho(\eta, \zeta) \le \rho_s(\sigma_\eta, \sigma_\zeta)$ for all $\eta, \zeta \in \partial G$,
   yielding `orbitRel_of_shiftTailEquiv_boundaryTypeMap`.
2. **Tubular finite-partition bound (Lemma 4.3, `\label{lemma:bound}`)**:
   `exists_partition_boundaryTypeMap_rhoBall`, `exists_partition_boundaryTypeMap_openBall`,
   `meetsAtMostClasses_shiftTailEquiv_image_rhoBall`, and
   `meetsAtMostClasses_shiftTailEquiv_image_orbit` show that the $\Phi$-image of every
   $\rho$-ball of radius $r > 0$ partitions into at most $M_{5\delta}^2$ pieces of
   $\rho_s$-diameter strictly less than $8(r + 3\delta + 2)$, and every $\rho$-ball or group orbit
   meets at most $M_{5\delta}^2$ shift tail equivalence classes.

## Main declarations

- `Papers.«arxiv-2306.02056».cayleyRayLimit_minTypeRay`,
  `Papers.«arxiv-2306.02056».edist_schreierGraph_le_shiftFunctionalGraph`,
  `Papers.«arxiv-2306.02056».pathEDist_schreierGraph_le_shiftFunctionalGraph`,
  `Papers.«arxiv-2306.02056».orbitRel_of_shiftTailEquiv_boundaryTypeMap`
- `Papers.«arxiv-2306.02056».exists_partition_boundaryTypeMap_rhoBall`,
  `Papers.«arxiv-2306.02056».exists_partition_boundaryTypeMap_openBall`,
  `Papers.«arxiv-2306.02056».meetsAtMostClasses_shiftTailEquiv_image_rhoBall`,
  `Papers.«arxiv-2306.02056».meetsAtMostClasses_shiftTailEquiv_image_orbit`

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{S.main}`):
- Lemma 4.3 (`\label{lemma:bound}`, lines 536–577) and orbit finiteness (lines 594–601):
  `exists_partition_boundaryTypeMap_rhoBall`, `exists_partition_boundaryTypeMap_openBall`,
  `meetsAtMostClasses_shiftTailEquiv_image_rhoBall`,
  `meetsAtMostClasses_shiftTailEquiv_image_orbit`.
- Claim 4.4 (`\label{claim:bound}`, lines 620–641) and redundancy remark (lines 591–592):
  `edist_schreierGraph_le_shiftFunctionalGraph`,
  `pathEDist_schreierGraph_le_shiftFunctionalGraph`, `orbitRel_of_shiftTailEquiv_boundaryTypeMap`.

-/

public section

open Descriptive Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

/-! ### 1. Claim 4.4: Schreier Distance Bounded by Shift-Graph Distance -/

section ClaimBound

lemma cayleyRayLimit_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    cayleyRayLimit hS hG (isCombGeodesicRay_minTypeRay hS hG η) = η := by
  have hmem := mem_cayleyCGRSet_iff.mp (minTypeRay_mem_cayleyCGRSet hS hG η)
  exact hmem.choose_spec.2

private lemma mul_minTypeRay_shift_eq_rayOfType {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG)
    (k n : ℕ) :
    (minTypeRay hS hG η k)⁻¹ * minTypeRay hS hG η (k + n) =
      rayOfType (1 : G) (PiNat.shift^[k] (boundaryTypeMap hS hG η)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, minTypeRay_succ, ← mul_assoc, ih, rayOfType_succ,
      PiNat.shift_iterate_apply, add_comm n k]

private lemma dist_one_inv_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG)
    (k : ℕ) :
    (SimpleGraph.mulCayley S).dist (1 : G) (minTypeRay hS hG η k)⁻¹ = k := by
  have hray := isCombGeodesicRay_minTypeRay hS hG η
  have h1 := dist_mulCayley_mul_left S (minTypeRay hS hG η k) (1 : G) (minTypeRay hS hG η k)⁻¹
  rw [mul_one, mul_inv_cancel, SimpleGraph.dist_comm] at h1
  rw [← h1, ← minTypeRay_zero hS hG η, hray.dist_of_le (Nat.zero_le k), Nat.sub_zero]

/-- **Claim 4.4 (`edist` form, `\label{claim:bound}`, `main.tex` lines 620–641)**:
`(schreierGraph S (CayleyBoundary hS hG)).edist η ζ ≤
  (PiNat.shiftFunctionalGraph S).edist (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ)`. -/
theorem edist_schreierGraph_le_shiftFunctionalGraph {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η ζ : CayleyBoundary hS hG) :
    (schreierGraph S (CayleyBoundary hS hG)).edist η ζ ≤
      (PiNat.shiftFunctionalGraph S).edist
        (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) := by
  cases hed : (PiNat.shiftFunctionalGraph S).edist
      (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) with
  | top => exact le_top
  | coe m =>
    obtain ⟨n₀, n₁, hsum, hsh⟩ := PiNat.edist_shiftFunctionalGraph_le_iff.mp (by rw [hed])
    let g : G := (minTypeRay hS hG η n₀)⁻¹
    let h : G := (minTypeRay hS hG ζ n₁)⁻¹
    let hγ₀ := ((isCombGeodesicRay_minTypeRay hS hG η).shift n₀).map_iso
      (SimpleGraph.mulCayleyLeftIso S g)
    let hγ₁ := ((isCombGeodesicRay_minTypeRay hS hG ζ).shift n₁).map_iso
      (SimpleGraph.mulCayleyLeftIso S h)
    have hray_eq : (fun n : ℕ ↦ g * minTypeRay hS hG η (n₀ + n)) =
        (fun n : ℕ ↦ h * minTypeRay hS hG ζ (n₁ + n)) := by
      funext n
      rw [mul_minTypeRay_shift_eq_rayOfType, mul_minTypeRay_shift_eq_rayOfType, hsh]
    have hlim₀ : cayleyRayLimit hS hG hγ₀ = g • η := by
      calc cayleyRayLimit hS hG hγ₀
          = g • cayleyRayLimit hS hG ((isCombGeodesicRay_minTypeRay hS hG η).shift n₀) :=
            (smul_cayleyRayLimit hS hG g _).symm
        _ = g • cayleyRayLimit hS hG (isCombGeodesicRay_minTypeRay hS hG η) := by
            rw [cayleyRayLimit_shift]
        _ = g • η := by rw [cayleyRayLimit_minTypeRay]
    have hlim₁ : cayleyRayLimit hS hG hγ₁ = h • ζ := by
      calc cayleyRayLimit hS hG hγ₁
          = h • cayleyRayLimit hS hG ((isCombGeodesicRay_minTypeRay hS hG ζ).shift n₁) :=
            (smul_cayleyRayLimit hS hG h _).symm
        _ = h • cayleyRayLimit hS hG (isCombGeodesicRay_minTypeRay hS hG ζ) := by
            rw [cayleyRayLimit_shift]
        _ = h • ζ := by rw [cayleyRayLimit_minTypeRay]
    have hlim_eq : g • η = h • ζ := by
      rw [← hlim₀, ← hlim₁]
      congr 1
    have hact : (h⁻¹ * g) • η = ζ := by
      rw [mul_smul, hlim_eq, inv_smul_smul]
    have hdist_hg : (SimpleGraph.mulCayley S).dist 1 (h⁻¹ * g) ≤ m := by
      have htri := hS.connected_mulCayley.dist_triangle (u := (1 : G)) (v := h⁻¹) (w := h⁻¹ * g)
      have h1h : (SimpleGraph.mulCayley S).dist 1 h⁻¹ = n₁ := by
        dsimp only [h]
        rw [inv_inv, ← minTypeRay_zero hS hG ζ,
          (isCombGeodesicRay_minTypeRay hS hG ζ).dist_of_le (Nat.zero_le n₁), Nat.sub_zero]
      have hhg : (SimpleGraph.mulCayley S).dist h⁻¹ (h⁻¹ * g) = n₀ := by
        have htr := dist_mulCayley_mul_left S h⁻¹ (1 : G) g
        rw [mul_one] at htr
        rw [htr]
        exact dist_one_inv_minTypeRay hS hG η n₀
      rw [h1h, hhg] at htri
      omega
    exact (edist_schreierGraph_le_iff hS).mpr ⟨h⁻¹ * g, hact, hdist_hg⟩

/-- **Claim 4.4 (`\label{claim:bound}`, `main.tex` lines 620–641)**:
$\rho(\eta, \zeta) \le \rho_s(\sigma_\eta, \sigma_\zeta)$ for all $\eta, \zeta \in \partial G$. -/
theorem pathEDist_schreierGraph_le_shiftFunctionalGraph {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η ζ : CayleyBoundary hS hG) :
    (schreierGraph S (CayleyBoundary hS hG)).pathEDist η ζ ≤
      (PiNat.shiftFunctionalGraph S).pathEDist
        (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) :=
  ENat.toENNReal_le.mpr (edist_schreierGraph_le_shiftFunctionalGraph hS hG η ζ)

/-- Shift tail equivalence of `boundaryTypeMap` images implies orbit equivalence in `∂G`
(`main.tex` line 592). -/
lemma orbitRel_of_shiftTailEquiv_boundaryTypeMap {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {η ζ : CayleyBoundary hS hG}
    (hsh : PiNat.ShiftTailEquiv (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ)) :
    MulAction.orbitRel G (CayleyBoundary hS hG) η ζ := by
  have hed_lt : (PiNat.shiftFunctionalGraph S).edist
      (boundaryTypeMap hS hG η) (boundaryTypeMap hS hG ζ) < ⊤ :=
    (PiNat.shiftFunctionalGraph S).edist_ne_top_iff_reachable.mpr
      (PiNat.reachable_shiftFunctionalGraph_iff.mpr hsh) |>.lt_top
  have hreach : (schreierGraph S (CayleyBoundary hS hG)).Reachable η ζ :=
    (schreierGraph S (CayleyBoundary hS hG)).edist_ne_top_iff_reachable.mp
      ((edist_schreierGraph_le_shiftFunctionalGraph hS hG η ζ).trans_lt hed_lt).ne
  rw [← reachableSetoid_schreierGraph_eq_orbitRel hS.inv_eq_self hS.closure_eq_top]
  exact hreach

end ClaimBound

/-! ### 2. Lemma 4.3: Tubular Finite-Partition and Tail-Class Bound -/

section LemmaBound

private lemma rayType_shift_mul_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (g : G)
    (ζ : CayleyBoundary hS hG) (k n : ℕ) :
    ((g * minTypeRay hS hG ζ (k + n))⁻¹ * (g * minTypeRay hS hG ζ (k + (n + 1)))) =
      ((PiNat.shift^[k] (boundaryTypeMap hS hG ζ) n : S) : G) := by
  rw [← Nat.add_assoc, minTypeRay_succ, PiNat.shift_iterate_apply, add_comm n k]
  group

private lemma pathEDist_boundaryTypeMap_le_of_shifted_ray_eq {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {g₁ g₂ : G} {ζ₁ ζ₂ : CayleyBoundary hS hG} {T₁ T₂ : ℕ}
    (heq : (fun n : ℕ ↦ g₁ * minTypeRay hS hG ζ₁ (T₁ + n)) =
      (fun n : ℕ ↦ g₂ * minTypeRay hS hG ζ₂ (T₂ + n))) :
    PiNat.shift^[T₁] (boundaryTypeMap hS hG ζ₁) =
      PiNat.shift^[T₂] (boundaryTypeMap hS hG ζ₂) := by
  ext n
  have hn := congr_fun heq n
  have hn1 := congr_fun heq (n + 1)
  rw [← rayType_shift_mul_minTypeRay hS hG g₁ ζ₁ T₁ n, hn, hn1,
    rayType_shift_mul_minTypeRay hS hG g₂ ζ₂ T₂ n]

private lemma finite_ncard_le_of_no_inj_fin {α : Type*} {U : Set α} {N : ℕ}
    (hno : ¬ ∃ f : Fin (N + 1) → U, Function.Injective f) :
    U.Finite ∧ U.ncard ≤ N := by
  classical
  by_cases hfin : U.Finite
  · refine ⟨hfin, ?_⟩
    by_contra hgt
    have hcard : N + 1 ≤ hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card U hfin]; omega
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hcard
    have e := (t.equivFinOfCardEq htcard).symm
    refine hno ⟨fun i ↦ ⟨(e i).1, hfin.mem_toFinset.mp (htsub (e i).2)⟩, fun i j hij ↦ ?_⟩
    exact e.injective (Subtype.ext (congrArg (fun x : U ↦ (x : α)) hij))
  · exfalso
    have hinf : U.Infinite := hfin
    let emb := hinf.natEmbedding
    exact hno ⟨fun i ↦ emb i.1, fun i j hij ↦ Fin.ext (emb.injective hij)⟩

/-- Core Lemma 4.3 partition engine for any subset `B` contained in the closed `r`-ball around
`η`: produces a partition of `boundaryTypeMap hS hG '' B` into at most `M ^ 2` nonempty sets,
each of `(PiNat.shiftFunctionalGraph S).pathEDist`-diameter strictly below `8 * (r + 3 * δ + 1)`.
-/
private lemma exists_partition_boundaryTypeMap_subset_rhoBall {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M)
    (η : CayleyBoundary hS hG) {r : ℝ} (hr : 0 < r)
    {B : Set (CayleyBoundary hS hG)}
    (hB : B ⊆ Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
      η (ENNReal.ofReal r)) :
    ∃ P : Finset (Set (ℕ → S)),
      P.card ≤ M ^ 2 ∧
      (∀ A ∈ P, A.Nonempty) ∧
      (P : Set (Set (ℕ → S))).PairwiseDisjoint id ∧
      (⋃ A ∈ P, A) = boundaryTypeMap hS hG '' B ∧
      ∀ A ∈ P, ∀ ⦃σ₁ σ₂ : ℕ → S⦄, σ₁ ∈ A → σ₂ ∈ A →
        (PiNat.shiftFunctionalGraph S).pathEDist σ₁ σ₂ < ENNReal.ofReal (8 * (r + 3 * δ + 1)) := by
  classical
  let _ := locallyFiniteMulCayley hS.finite hS.inv_eq_self
  let T : ℕ := ⌊2 * (r + 3 * δ + 1)⌋₊
  have hT_nonneg : 0 ≤ 2 * (r + 3 * δ + 1) := by linarith [hδ.pos]
  have hT_le : (T : ℝ) ≤ 2 * (r + 3 * δ + 1) := Nat.floor_le hT_nonneg
  have hchoice : ∀ ζ : B, ∃ (g : G) (Tζ : ℕ),
      (Tζ : ℝ) < 4 * (r + 3 * δ + 1) ∧
      ∀ n : ℕ, ((SimpleGraph.mulCayley S).dist (minTypeRay hS hG η (T + n))
        (g * minTypeRay hS hG ζ.1 (Tζ + n)) : ℝ) ≤ 5 * δ := by
    intro ⟨ζ, hζ⟩
    have hball : (schreierGraph S (CayleyBoundary hS hG)).pathEDist ζ η ≤ ENNReal.ofReal r := by
      rw [(schreierGraph S (CayleyBoundary hS hG)).pathEDist_comm]
      exact hB hζ
    obtain ⟨g, hgη, hdg⟩ := exists_smul_eq_and_dist_le_of_pathEDist_le hS hr.le hball
    have hγ₀ := isCombGeodesicRay_minTypeRay hS hG η
    have hγ₁ := isCombGeodesicRay_mul_minTypeRay hS hG g ζ
    have hasymp : IsAsymptoticRay (SimpleGraph.mulCayley S)
        (minTypeRay hS hG η) (fun n ↦ g * minTypeRay hS hG ζ n) := by
      rw [isAsymptoticRay_iff_reachable_and_bdd_dist hγ₀ hγ₁]
      refine ⟨hS.connected_mulCayley _ _, ?_⟩
      obtain ⟨ν, hrips⟩ := exists_isRipsHyperbolicWith_mulCayley hS hG
      have hlim_η := cayleyRayLimit_minTypeRay hS hG η
      have hlim_gζ : cayleyRayLimit hS hG hγ₁ = η := by
        have h1 := smul_cayleyRayLimit hS hG g (isCombGeodesicRay_minTypeRay hS hG ζ)
        rw [cayleyRayLimit_minTypeRay, hgη] at h1
        exact h1.symm
      exact (cayleyRayLimit_eq_iff_bdd_dist hS hG hγ₀ hγ₁).mp (hlim_η.trans hlim_gζ.symm)
    obtain ⟨T₀, T₁, hT₀_lt, hT₁_lt, htub⟩ :=
      exists_tubular_shifts_strict hδ hγ₀ hγ₁ hasymp
    have h0_eq : (SimpleGraph.mulCayley S).dist (minTypeRay hS hG η 0) (g * minTypeRay hS hG ζ 0) =
        (SimpleGraph.mulCayley S).dist (1 : G) g := by
      simp [minTypeRay_zero]
    rw [h0_eq] at hT₀_lt hT₁_lt
    have hdg' : ((SimpleGraph.mulCayley S).dist (1 : G) g : ℝ) ≤ r := by
      simpa using hdg
    have hT₀_real : (T₀ : ℝ) < 2 * (r + 3 * δ + 1) := by linarith
    have hT₁_real : (T₁ : ℝ) < 2 * (r + 3 * δ + 1) := by linarith
    have hT₀_lt_fl : (T₀ : ℝ) < (T : ℝ) + 1 := hT₀_real.trans (Nat.lt_floor_add_one _)
    have hT₀_le : T₀ ≤ T := by
      have : T₀ < T + 1 := by exact_mod_cast hT₀_lt_fl
      omega
    let Tζ : ℕ := T₁ + (T - T₀)
    refine ⟨g, Tζ, ?_, fun n ↦ ?_⟩
    · have hsub_le : (Tζ : ℝ) = (T₁ : ℝ) + ((T - T₀ : ℕ) : ℝ) := by
        dsimp [Tζ]; push_cast; rfl
      have hTsub_le : ((T - T₀ : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T T₀)
      linarith
    · have h1 : T + n = T₀ + ((T - T₀) + n) := by omega
      have h2 : Tζ + n = T₁ + ((T - T₀) + n) := by omega
      rw [h1, h2]
      exact htub ((T - T₀) + n)
  choose g_of T_of hT_bound htub_of using hchoice
  let u_of : B → (ℕ → G) := fun ζ n ↦ g_of ζ * minTypeRay hS hG ζ.1 (T_of ζ + n)
  let U : Set (ℕ → G) := Set.range u_of
  have hU_no_inj : ¬ ∃ f : Fin (M ^ 2 + 1) → U, Function.Injective f := by
    rintro ⟨f, hf_inj⟩
    choose ζ_of hζ_of using fun i : Fin (M ^ 2 + 1) ↦ (f i).2
    let diffN : Fin (M ^ 2 + 1) × Fin (M ^ 2 + 1) → ℕ := fun p ↦
      if h : (f p.1 : ℕ → G) ≠ (f p.2 : ℕ → G) then
        @Nat.find (fun n ↦ (f p.1 : ℕ → G) n ≠ (f p.2 : ℕ → G) n)
          (Classical.decPred _) (Function.ne_iff.mp h)
      else 0
    let N : ℕ := Finset.univ.sup diffN
    let B₀ : Set G :=
      {y : G | ((SimpleGraph.mulCayley S).dist (minTypeRay hS hG η T) y : ℝ) ≤ 5 * δ}
    let B₁ : Set G :=
      {y : G | ((SimpleGraph.mulCayley S).dist (minTypeRay hS hG η (T + N)) y : ℝ) ≤ 5 * δ}
    have hB₀_fin : B₀.Finite := hS.finite_closedBall_mulCayley _ _
    have hB₁_fin : B₁.Finite := hS.finite_closedBall_mulCayley _ _
    have hprod_fin : (B₀ ×ˢ B₁).Finite := hB₀_fin.prod hB₁_fin
    have hprod_card : hprod_fin.toFinset.card ≤ M ^ 2 := by
      rw [← Set.ncard_eq_toFinset_card _ hprod_fin, Set.ncard_prod]
      calc B₀.ncard * B₁.ncard ≤ M * M := Nat.mul_le_mul (hM _) (hM _)
        _ = M ^ 2 := by ring
    let mapPair : Fin (M ^ 2 + 1) → hprod_fin.toFinset := fun i ↦
      ⟨((f i : ℕ → G) 0, (f i : ℕ → G) N), hprod_fin.mem_toFinset.mpr ⟨?_, ?_⟩⟩
    · have hlt : Fintype.card hprod_fin.toFinset < Fintype.card (Fin (M ^ 2 + 1)) := by
        simp only [Fintype.card_coe, Fintype.card_fin]
        omega
      obtain ⟨i, j, hij, heq_pair⟩ := Fintype.exists_ne_map_eq_of_card_lt mapPair hlt
      have h0_eq : u_of (ζ_of i) 0 = u_of (ζ_of j) 0 := by
        simpa [mapPair, hζ_of i, hζ_of j] using congrArg (Prod.fst ∘ Subtype.val) heq_pair
      have hN_eq : u_of (ζ_of i) N = u_of (ζ_of j) N := by
        simpa [mapPair, hζ_of i, hζ_of j] using congrArg (Prod.snd ∘ Subtype.val) heq_pair
      have hseg := mul_minTypeRay_segment_eq_of_endpoints_eq hS hG
        (by simpa [u_of] using h0_eq) (by simpa [u_of] using hN_eq)
      have hne_f : (f i : ℕ → G) ≠ (f j : ℕ → G) :=
        fun h ↦ hij (hf_inj (Subtype.ext h))
      let n₀ := @Nat.find (fun n ↦ (f i : ℕ → G) n ≠ (f j : ℕ → G) n)
        (Classical.decPred _) (Function.ne_iff.mp hne_f)
      have hn₀_spec : (f i : ℕ → G) n₀ ≠ (f j : ℕ → G) n₀ :=
        @Nat.find_spec (fun n ↦ (f i : ℕ → G) n ≠ (f j : ℕ → G) n)
          (Classical.decPred _) (Function.ne_iff.mp hne_f)
      have hn₀_le : n₀ ≤ N := by
        have hle := Finset.le_sup (f := diffN) (Finset.mem_univ (i, j))
        change diffN (i, j) ≤ N at hle
        dsimp only [diffN] at hle
        split_ifs at hle
        exact hle
      have heq_n₀ := hseg n₀ hn₀_le
      apply hn₀_spec
      rw [← hζ_of i, ← hζ_of j]
      simpa [u_of] using heq_n₀
    · simpa [B₀, ← hζ_of i, u_of] using htub_of (ζ_of i) 0
    · simpa [B₁, ← hζ_of i, u_of] using htub_of (ζ_of i) N
  obtain ⟨hU_fin, hU_card⟩ := finite_ncard_le_of_no_inj_fin hU_no_inj
  let F_U : Finset (ℕ → G) := hU_fin.toFinset
  have hF_U_card : F_U.card ≤ M ^ 2 := by
    rwa [← Set.ncard_eq_toFinset_card U hU_fin]
  let partOf : (ℕ → G) → Set (ℕ → S) := fun u ↦
    {σ : ℕ → S | ∃ ζ : B, boundaryTypeMap hS hG ζ.1 = σ ∧ u_of ζ = u}
  let P : Finset (Set (ℕ → S)) := F_U.image partOf
  refine ⟨P, (Finset.card_image_le).trans hF_U_card, ?_, ?_, ?_, ?_⟩
  · rintro A hA
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ζ, rfl⟩ := hU_fin.mem_toFinset.mp hu
    exact ⟨boundaryTypeMap hS hG ζ.1, ζ, rfl, rfl⟩
  · rintro A hA C hC hAC
    rw [Function.onFun, Set.disjoint_left]
    intro σ hσA hσC
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨ζ₁, rfl, hu₁⟩ := hσA
    obtain ⟨ζ₂, hΦ, hu₂⟩ := hσC
    have hζ_eq : ζ₁ = ζ₂ := Subtype.ext (injective_boundaryTypeMap hS hG hΦ.symm)
    subst hζ_eq
    have : u₁ = u₂ := hu₁.symm.trans hu₂
    subst this
    exact hAC rfl
  · ext σ
    simp only [P, Set.mem_iUnion, Finset.mem_image, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨A, ⟨u, _, rfl⟩, ζ, rfl, _⟩
      exact ⟨ζ.1, ζ.2, rfl⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have hu : u_of ⟨ζ, hζ⟩ ∈ F_U := hU_fin.mem_toFinset.mpr ⟨⟨ζ, hζ⟩, rfl⟩
      exact ⟨partOf (u_of ⟨ζ, hζ⟩), ⟨u_of ⟨ζ, hζ⟩, hu, rfl⟩, ⟨ζ, hζ⟩, rfl, rfl⟩
  · intro A hA σ₁ σ₂ hσ₁ hσ₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ζ₁, rfl, hu₁⟩ := hσ₁
    obtain ⟨ζ₂, rfl, hu₂⟩ := hσ₂
    have hsh := pathEDist_boundaryTypeMap_le_of_shifted_ray_eq hS hG (hu₁.trans hu₂.symm)
    have hed : (PiNat.shiftFunctionalGraph S).pathEDist
        (boundaryTypeMap hS hG ζ₁.1) (boundaryTypeMap hS hG ζ₂.1) ≤
        ((T_of ζ₁ + T_of ζ₂ : ℕ) : ℝ≥0∞) :=
      PiNat.pathEDist_shiftFunctionalGraph_le_iff.mpr ⟨T_of ζ₁, T_of ζ₂, le_rfl, hsh⟩
    have hsum_lt : ((T_of ζ₁ + T_of ζ₂ : ℕ) : ℝ) < 8 * (r + 3 * δ + 1) := by
      have h1 := hT_bound ζ₁
      have h2 := hT_bound ζ₂
      push_cast
      linarith
    have hlt_enn : ((T_of ζ₁ + T_of ζ₂ : ℕ) : ℝ≥0∞) < ENNReal.ofReal (8 * (r + 3 * δ + 1)) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.pos])]
      exact hsum_lt
    exact lt_of_le_of_lt hed hlt_enn

/-- **Lemma 4.3 (closed ball form, `\label{lemma:bound}`, `main.tex` lines 536–544)**:
the `boundaryTypeMap` image of any closed ball `rhoBall ... η (ENNReal.ofReal r)` (`r > 0`) can be
partitioned into at most `M ^ 2` nonempty sets of `(PiNat.shiftFunctionalGraph S).pathEDist`
diameter `< ENNReal.ofReal (8 * (r + 3 * δ + 2))`. -/
theorem exists_partition_boundaryTypeMap_rhoBall {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M)
    (η : CayleyBoundary hS hG) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (Set (ℕ → S)),
      P.card ≤ M ^ 2 ∧
      (∀ A ∈ P, A.Nonempty) ∧
      (P : Set (Set (ℕ → S))).PairwiseDisjoint id ∧
      (⋃ A ∈ P, A) =
        boundaryTypeMap hS hG ''
          Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
            η (ENNReal.ofReal r) ∧
      ∀ A ∈ P, ∀ ⦃σ₁ σ₂ : ℕ → S⦄, σ₁ ∈ A → σ₂ ∈ A →
        (PiNat.shiftFunctionalGraph S).pathEDist σ₁ σ₂ < ENNReal.ofReal (8 * (r + 3 * δ + 2)) := by
  obtain ⟨P, hcard, hne, hdisj, hunion, hdiam⟩ :=
    exists_partition_boundaryTypeMap_subset_rhoBall hS hG hδ hM η hr Subset.rfl
  refine ⟨P, hcard, hne, hdisj, hunion, fun A hA σ₁ σ₂ h₁ h₂ ↦ ?_⟩
  exact (hdiam A hA h₁ h₂).trans_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Lemma 4.3 (open ball form, `\label{lemma:bound}`, `main.tex` lines 536–544)**:
the `boundaryTypeMap` image of `{ζ | ρ η ζ < ENNReal.ofReal r}` (`r > 0`) can be partitioned into
at most `M ^ 2` nonempty sets of `ρ_s`-diameter `< ENNReal.ofReal (8 * (r + 3 * δ + 2))`. -/
theorem exists_partition_boundaryTypeMap_openBall {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M)
    (η : CayleyBoundary hS hG) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (Set (ℕ → S)),
      P.card ≤ M ^ 2 ∧
      (∀ A ∈ P, A.Nonempty) ∧
      (P : Set (Set (ℕ → S))).PairwiseDisjoint id ∧
      (⋃ A ∈ P, A) =
        boundaryTypeMap hS hG ''
          {ζ : CayleyBoundary hS hG |
            (schreierGraph S (CayleyBoundary hS hG)).pathEDist η ζ < ENNReal.ofReal r} ∧
      ∀ A ∈ P, ∀ ⦃σ₁ σ₂ : ℕ → S⦄, σ₁ ∈ A → σ₂ ∈ A →
        (PiNat.shiftFunctionalGraph S).pathEDist σ₁ σ₂ < ENNReal.ofReal (8 * (r + 3 * δ + 2)) := by
  obtain ⟨P, hcard, hne, hdisj, hunion, hdiam⟩ :=
    exists_partition_boundaryTypeMap_subset_rhoBall hS hG hδ hM η hr
      (B := {ζ : CayleyBoundary hS hG |
        (schreierGraph S (CayleyBoundary hS hG)).pathEDist η ζ < ENNReal.ofReal r})
      (fun _ h ↦ Descriptive.mem_rhoBall_iff.mpr (le_of_lt h))
  refine ⟨P, hcard, hne, hdisj, hunion, fun A hA σ₁ σ₂ h₁ h₂ ↦ ?_⟩
  exact (hdiam A hA h₁ h₂).trans_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Lemma 4.3 (tail-equivalence class bound, `\label{lemma:bound}`, `main.tex` lines 542–544)**:
the `boundaryTypeMap` image of `rhoBall ... η (ENNReal.ofReal r)` meets at most `M ^ 2` classes
of `PiNat.shiftTailEquivSetoid S`. -/
theorem meetsAtMostClasses_shiftTailEquiv_image_rhoBall {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M)
    (η : CayleyBoundary hS hG) {r : ℝ} (hr : 0 < r) :
    Descriptive.MeetsAtMostClasses (PiNat.shiftTailEquivSetoid S)
      (boundaryTypeMap hS hG ''
        Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist η (ENNReal.ofReal r))
      (M ^ 2) := by
  classical
  obtain ⟨P, hcard, hne, _, hunion, hdiam⟩ :=
    exists_partition_boundaryTypeMap_rhoBall hS hG hδ hM η hr
  let rep : Set (ℕ → S) → Set (ℕ → S) := fun A ↦
    if hA : A.Nonempty then {τ : ℕ → S | PiNat.shiftTailEquivSetoid S hA.some τ} else ∅
  have hsub : Descriptive.classesMeeting (PiNat.shiftTailEquivSetoid S)
      (boundaryTypeMap hS hG ''
        Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
          η (ENNReal.ofReal r)) ⊆
      (P.image rep : Set (Set (ℕ → S))) := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [← hunion] at hσ
    obtain ⟨A, hAP, hσA⟩ := Set.mem_iUnion₂.mp hσ
    have hAne : A.Nonempty := hne A hAP
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A, hAP, ?_⟩)
    simp only [rep, hAne, ↓reduceDIte]
    refine (Descriptive.equivClass_eq_iff (PiNat.shiftTailEquivSetoid S).iseqv).mpr ?_
    have hlt := (hdiam A hAP hAne.some_mem hσA).trans_le (le_of_lt ENNReal.ofReal_lt_top)
    exact PiNat.reachable_shiftFunctionalGraph_iff.mp
      ((PiNat.shiftFunctionalGraph S).edist_ne_top_iff_reachable.mp
        (by simpa [SimpleGraph.pathEDist_apply] using hlt.ne))
  rw [Descriptive.meetsAtMostClasses_iff]
  calc (Descriptive.classesMeeting (PiNat.shiftTailEquivSetoid S) _).encard
      ≤ (P.image rep : Set (Set (ℕ → S))).encard := Set.encard_le_encard hsub
    _ = ((P.image rep).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (P.card : ℕ∞) := ENat.natCast_le_natCast.mpr Finset.card_image_le
    _ ≤ ((M ^ 2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hcard

/-- Every group orbit `{ζ | MulAction.orbitRel G (CayleyBoundary hS hG) η ζ}` maps under
`boundaryTypeMap hS hG` into a set meeting at most `M ^ 2` shift tail equivalence classes
(`main.tex` lines 594–601). -/
theorem meetsAtMostClasses_shiftTailEquiv_image_orbit {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) {M : ℕ}
    (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ 5 * δ}.ncard ≤ M)
    (η : CayleyBoundary hS hG) :
    Descriptive.MeetsAtMostClasses (PiNat.shiftTailEquivSetoid S)
      (boundaryTypeMap hS hG '' {ζ : CayleyBoundary hS hG |
        MulAction.orbitRel G (CayleyBoundary hS hG) η ζ})
      (M ^ 2) := by
  classical
  by_contra hnot
  have hno : ¬ ∃ f : Fin (M ^ 2 + 1) →
      Descriptive.classesMeeting (PiNat.shiftTailEquivSetoid S)
        (boundaryTypeMap hS hG '' {ζ | MulAction.orbitRel G (CayleyBoundary hS hG) η ζ}),
      Function.Injective f := by
    rintro ⟨f, hf⟩
    choose σ hσ hσC using fun i : Fin (M ^ 2 + 1) ↦ (f i).2
    choose ζ hζorb hζΦ using hσ
    have hreach : ∀ i : Fin (M ^ 2 + 1),
        (schreierGraph S (CayleyBoundary hS hG)).Reachable η (ζ i) := fun i ↦ by
      change (schreierGraph S (CayleyBoundary hS hG)).reachableSetoid η (ζ i)
      rw [reachableSetoid_schreierGraph_eq_orbitRel hS.inv_eq_self hS.closure_eq_top]
      exact hζorb i
    let dOf : Fin (M ^ 2 + 1) → ℕ := fun i ↦
      (schreierGraph S (CayleyBoundary hS hG)).dist η (ζ i)
    let r : ℝ := ((Finset.univ.sup dOf : ℕ) : ℝ) + 1
    have hr : 0 < r := by positivity
    have hsub_ball : ∀ i : Fin (M ^ 2 + 1),
        ζ i ∈ Descriptive.rhoBall (schreierGraph S (CayleyBoundary hS hG)).pathEDist
          η (ENNReal.ofReal r) := fun i ↦ by
      rw [Descriptive.mem_rhoBall_iff, SimpleGraph.pathEDist_apply, ← (hreach i).coe_dist_eq_edist,
        ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hr.le]
      have hle : dOf i ≤ Finset.univ.sup dOf := Finset.le_sup (Finset.mem_univ i)
      have hle' : (dOf i : ℝ) ≤ ((Finset.univ.sup dOf : ℕ) : ℝ) := by exact_mod_cast hle
      dsimp [dOf] at hle'
      linarith
    have hball_cls := meetsAtMostClasses_shiftTailEquiv_image_rhoBall hS hG hδ hM η hr
    rw [Descriptive.meetsAtMostClasses_iff_finite_and_ncard_le] at hball_cls
    let clsMap : Fin (M ^ 2 + 1) → hball_cls.1.toFinset := fun i ↦
      ⟨{τ | PiNat.shiftTailEquivSetoid S (σ i) τ},
        hball_cls.1.mem_toFinset.mpr ⟨σ i, ⟨ζ i, hsub_ball i, hζΦ i⟩, rfl⟩⟩
    have hlt : Fintype.card hball_cls.1.toFinset < Fintype.card (Fin (M ^ 2 + 1)) := by
      rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hball_cls.1, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, heq_cls⟩ := Fintype.exists_ne_map_eq_of_card_lt clsMap hlt
    have heq_set : {τ | PiNat.shiftTailEquivSetoid S (σ i) τ} =
        {τ | PiNat.shiftTailEquivSetoid S (σ j) τ} := congrArg Subtype.val heq_cls
    have hf_eq : f i = f j := Subtype.ext ((hσC i).symm.trans (heq_set.trans (hσC j)))
    exact hij (hf hf_eq)
  obtain ⟨hfin, hcard⟩ := finite_ncard_le_of_no_inj_fin hno
  exact hnot (Descriptive.meetsAtMostClasses_iff_finite_and_ncard_le.mpr ⟨hfin, hcard⟩)

end LemmaBound

end Papers.arxiv_2306_02056
