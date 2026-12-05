module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea, "Conic
   cancellation laws and some applications", arXiv:2307.07185v1, https://arxiv.org/abs/2307.07185.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.ConeCompact
public import PaperLib.Optimization.SetOptimization.Gerstewitz

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Hull

/-!
# Conic Cancellation Laws

Conic variants of Rådström's cancellation law in real normed spaces relative to a proper convex
ordering cone `K : ProperCone ℝ E`, including:

1. **Metric and classical Rådström cancellation**: cancellation modulo
   `closure (convexHull ℝ (B + K))` for `K`-bounded sets `C`, specializing at `K = ⊥` to
   classical Rådström cancellation for bounded sets `C` and closed convex `B`.
2. **Weakly compact and weakly `K`-compact cancellation**: Hahn–Banach separation cancellation for
   weakly compact `C` and open `B`, the `ℓ²(ℕ)` closed-ball witness separating weak `K`-compactness
   from `K`-compactness, dual attainment on weakly `K`-compact sets, solid cones with interior
   offsets `B + interior K`, general proper cones with open `B`, set-order contrapositive
   invariance, Pontryagin-difference cancellation, and the planar ray counterexample showing
   `convexHull` cannot in general be dropped.
3. **Nonconvex cancellation via Gerstewitz scalarization**: structural properties and minimum
   attainment of `K.gerstewitz e` on weakly `K`-compact sets, and order-interval cancellation for
   `K`-compact `B` without convexity of `B`.

## Main declarations

- `Papers.arxiv_2307_07185.radstrom_cancel_closure_convex_cone`
- `Papers.arxiv_2307_07185.radstrom_cancel_of_isBounded`
- `Papers.arxiv_2307_07185.radstrom_cancel_weaklyCompact_open`
- `Papers.arxiv_2307_07185.closedBall_nonnegL2Cone_isWeaklyKCompact_not_isKCompact`
- `Papers.arxiv_2307_07185.exists_isMinOn_strongDual_of_isWeaklyKCompact`
- `Papers.arxiv_2307_07185.radstrom_cancel_solid_weaklyKCompact`
- `Papers.arxiv_2307_07185.convexHull_add_interior_eq_of_isKConvex`
- `Papers.arxiv_2307_07185.add_subset_add_interior_of_subset`
- `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact`
- `Papers.arxiv_2307_07185.not_add_subset_add_cone_of_not_subset`
- `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact_pontryagin`
- `Papers.arxiv_2307_07185.zero_mem_pontryaginSub_iff_subset`
- `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact_of_pontryagin`
- `Papers.arxiv_2307_07185.planarRay_counterexample_drop_convexHull`
- `Papers.arxiv_2307_07185.gerstewitz_properties`
- `Papers.arxiv_2307_07185.gerstewitz_properties_of_isSalient`
- `Papers.arxiv_2307_07185.exists_isMinOn_gerstewitz_of_isWeaklyKCompact`
- `Papers.arxiv_2307_07185.exists_isMinOn_gerstewitz_of_isSalient`
- `Papers.arxiv_2307_07185.radstrom_cancel_gerstewitz`

## Source correspondence

Formalizes Section 2 of `main.tex` (`arXiv:2307.07185v1`):
- Classical Rådström cancellation (L167–170):
  `Papers.arxiv_2307_07185.radstrom_cancel_of_isBounded`.
- Conic Rådström cancellation (`\label{pr_Rad_conic}`, L194–205):
  `Papers.arxiv_2307_07185.radstrom_cancel_closure_convex_cone`.
- Weakly compact / open cancellation (L240–251):
  `Papers.arxiv_2307_07185.radstrom_cancel_weaklyCompact_open`.
- `ℓ²(ℕ)` unit ball weak vs. strong `K`-compactness example (L289–324):
  `Papers.arxiv_2307_07185.closedBall_nonnegL2Cone_isWeaklyKCompact_not_isKCompact`.
- Dual attainment on weakly `K`-compact sets (`\label{lm_min}`, L326–329):
  `Papers.arxiv_2307_07185.exists_isMinOn_strongDual_of_isWeaklyKCompact`.
- Solid-cone weakly `K`-compact cancellation (`\label{prop_canc_sol}`, L367–378):
  `Papers.arxiv_2307_07185.radstrom_cancel_solid_weaklyKCompact`.
- Interior absorption remark (`\label{rmk_prop}`, L407–416): part 1 is
  `Papers.arxiv_2307_07185.convexHull_add_interior_eq_of_isKConvex`; part 2 is
  `Papers.arxiv_2307_07185.add_subset_add_interior_of_subset`.
- Open-set weakly `K`-compact cancellation (`\label{prop_comp_open_K}`, L420–431):
  `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact`.
- Set-order insensitivity corollary (L445–456):
  `Papers.arxiv_2307_07185.not_add_subset_add_cone_of_not_subset`.
- Pontryagin-difference cancellation (`\label{prop_comp_open_K_diff}`, L465–476):
  `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact_pontryagin`.
- Pontryagin inclusion reduction remark (L486–490):
  `Papers.arxiv_2307_07185.zero_mem_pontryaginSub_iff_subset`,
  `Papers.arxiv_2307_07185.radstrom_cancel_open_weaklyKCompact_of_pontryagin`.
- Planar ray counterexample to dropping `convexHull` (L496–501):
  `Papers.arxiv_2307_07185.planarRay_counterexample_drop_convexHull`.
- Gerstewitz functional properties (`\label{thm. phi}`, L518–537):
  `Papers.arxiv_2307_07185.gerstewitz_properties`,
  `Papers.arxiv_2307_07185.gerstewitz_properties_of_isSalient`.
- Gerstewitz minimum attainment on weakly `K`-compact sets (`\label{lm_min_fi}`, L539–542):
  `Papers.arxiv_2307_07185.exists_isMinOn_gerstewitz_of_isWeaklyKCompact`,
  `Papers.arxiv_2307_07185.exists_isMinOn_gerstewitz_of_isSalient`.
- Nonconvex conic cancellation via Gerstewitz scalarization (`\label{prop_comp_open_K_nonconvex}`,
  L578–592): `Papers.arxiv_2307_07185.radstrom_cancel_gerstewitz`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2307_07185

/-! ### Conic and classical Rådström cancellation -/

section BoundedCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conic Rådström cancellation law: if `C` is `K`-bounded and `A + C ⊆ C + B + K`, then
`A ⊆ closure (convexHull ℝ (B + K))`. -/
theorem radstrom_cancel_closure_convex_cone {K : ProperCone ℝ E} {A B C : Set E}
    (hC : K.IsKBounded C) (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ closure (convexHull ℝ (B + (K : Set E))) := by
  intro a ha
  classical
  obtain ⟨⟨c₀, hc₀C⟩, M, hMbdd, hCMK⟩ := ProperCone.isKBounded_iff.mp hC
  have hstep : ∀ c ∈ C, ∃ c' ∈ C, ∃ u ∈ B + (K : Set E), a + c = c' + u := by
    intro c hc
    have hac : a + c ∈ C + B + (K : Set E) := hsub (Set.add_mem_add ha hc)
    rw [add_assoc] at hac
    obtain ⟨c', hc', u, hu, hac_eq⟩ := Set.mem_add.mp hac
    exact ⟨c', hc', u, hu, hac_eq.symm⟩
  choose next_c hnext_c step_u hstep_u hstep_eq using
    fun c : ↥C ↦ hstep c.1 c.2
  let seq : ℕ → ↥C := Nat.rec ⟨c₀, hc₀C⟩ fun _ cur ↦ ⟨next_c cur, hnext_c cur⟩
  let u : ℕ → E := fun n ↦ step_u (seq n)
  have hu_mem : ∀ n, u n ∈ B + (K : Set E) := fun n ↦ hstep_u (seq n)
  have htele : ∀ n : ℕ, (∑ i ∈ Finset.range n, u i) - (n : ℝ) • a =
      (seq 0).1 - (seq n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hrec : a + (seq n).1 = (seq (n + 1)).1 + u n := hstep_eq (seq n)
      rw [Finset.sum_range_succ, Nat.cast_succ, add_smul, one_smul]
      have hstep_sub : u n - a = (seq n).1 - (seq (n + 1)).1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (u n), ← hrec, add_comm])
      calc
        ∑ i ∈ Finset.range n, u i + u n - ((n : ℝ) • a + a)
          = (∑ i ∈ Finset.range n, u i - (n : ℝ) • a) + (u n - a) := by abel
        _ = ((seq 0).1 - (seq n).1) + ((seq n).1 - (seq (n + 1)).1) := by rw [ih, hstep_sub]
        _ = (seq 0).1 - (seq (n + 1)).1 := by abel
  have hmk : ∀ n : ℕ, ∃ m ∈ M, ∃ k ∈ K, (seq n).1 = m + k := by
    intro n
    obtain ⟨m, hm, k, hk, hmk_eq⟩ := Set.mem_add.mp (hCMK (seq n).2)
    exact ⟨m, hm, k, hk, hmk_eq.symm⟩
  choose m hmM k hkK hseq_eq using hmk
  let avg : ℕ → E := fun n ↦
    ((n + 1 : ℝ)⁻¹) • ((∑ i ∈ Finset.range (n + 1), u i) + k (n + 1))
  have havg_mem : ∀ n : ℕ, avg n ∈ convexHull ℝ (B + (K : Set E)) := by
    intro n
    let v : Fin (n + 1) → E := fun i ↦ if i.1 = 0 then u 0 + k (n + 1) else u i.1
    have hv_mem : ∀ i : Fin (n + 1), v i ∈ convexHull ℝ (B + (K : Set E)) := by
      intro i
      refine subset_convexHull ℝ _ ?_
      dsimp only [v]
      split_ifs with hi
      · rw [← K.add_cone_idem B]
        exact Set.add_mem_add (hu_mem 0) (hkK (n + 1))
      · exact hu_mem i.1
    have hv_sum : ∑ i : Fin (n + 1), v i =
        (∑ i ∈ Finset.range (n + 1), u i) + k (n + 1) := by
      rw [← Fin.sum_univ_eq_sum_range u (n + 1), Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [v, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
      abel
    have hconv : (∑ i : Fin (n + 1), ((n + 1 : ℝ)⁻¹) • v i) ∈
        convexHull ℝ (B + (K : Set E)) := by
      refine (convex_convexHull ℝ (B + (K : Set E))).sum_mem
        (fun _ _ ↦ by positivity) ?_ fun i _ ↦ hv_mem i
      simp [Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0)]
    simpa only [avg, ← hv_sum, Finset.smul_sum] using hconv
  have havg_eq : ∀ n : ℕ, avg n = a + ((n + 1 : ℝ)⁻¹) • (c₀ - m (n + 1)) := by
    intro n
    have hsum : (∑ i ∈ Finset.range (n + 1), u i) + k (n + 1) =
        ((n + 1 : ℕ) : ℝ) • a + (c₀ - m (n + 1)) := by
      have ht := htele (n + 1)
      have hs0 : (seq 0).1 = c₀ := rfl
      have hsn : (seq (n + 1)).1 = m (n + 1) + k (n + 1) := hseq_eq (n + 1)
      rw [hs0, hsn] at ht
      calc
        (∑ i ∈ Finset.range (n + 1), u i) + k (n + 1)
          = (∑ i ∈ Finset.range (n + 1), u i - ((n + 1 : ℕ) : ℝ) • a) +
              ((n + 1 : ℕ) : ℝ) • a + k (n + 1) := by abel
        _ = (c₀ - (m (n + 1) + k (n + 1))) + ((n + 1 : ℕ) : ℝ) • a + k (n + 1) := by
          rw [ht]
        _ = ((n + 1 : ℕ) : ℝ) • a + (c₀ - m (n + 1)) := by abel
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    dsimp only [avg]
    rw [hsum, smul_add, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  obtain ⟨R, hR⟩ := hMbdd.exists_norm_le
  have htend : Tendsto avg atTop (𝓝 a) := by
    have hdiff : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • (c₀ - m (n + 1))) atTop (𝓝 (0 : E)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) * (‖c₀‖ + R))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hR _ (hmM (n + 1))))) (by positivity)
      · have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
        simpa using hlim.mul_const (‖c₀‖ + R)
    refine Tendsto.congr (fun n ↦ (havg_eq n).symm) ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hdiff
  exact mem_closure_of_tendsto htend (Eventually.of_forall havg_mem)

/-- Classical Rådström cancellation law: if `B` is closed and convex, `C` is nonempty and bounded,
and `A + C ⊆ C + B`, then `A ⊆ B`. -/
theorem radstrom_cancel_of_isBounded {A B C : Set E} (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hsub : A + C ⊆ C + B) : A ⊆ B := by
  have hB0 : B + ((⊥ : ProperCone ℝ E) : Set E) = B := by
    rw [ProperCone.coe_bot]
    ext x
    simp
  have hsubK : A + C ⊆ C + B + ((⊥ : ProperCone ℝ E) : Set E) := by
    rw [add_assoc, hB0]
    exact hsub
  have hcl := radstrom_cancel_closure_convex_cone (hCbdd.isKBounded ⊥ hCne) hsubK
  rwa [hB0, hBconv.convexHull_eq, hBcl.closure_eq] at hcl

end BoundedCancellation

/-! ### Weakly compact and weakly `K`-compact cancellation -/

section L2SeparationWitness

/-- In `ℓ²(ℕ)` ordered by the nonnegative cone `ProperCone.nonnegL2Cone`, the closed unit ball is
weakly `K`-compact yet neither `K`-sequentially compact nor `K`-compact. -/
theorem closedBall_nonnegL2Cone_isWeaklyKCompact_not_isKCompact :
    ProperCone.nonnegL2Cone.IsWeaklyKCompact
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
    ¬ ProperCone.nonnegL2Cone.IsKSeqCompact
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
    ¬ ProperCone.nonnegL2Cone.IsKCompact
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  ⟨ProperCone.isWeaklyKCompact_closedBall_nonnegL2Cone,
    ProperCone.not_isKSeqCompact_closedBall_nonnegL2Cone,
    ProperCone.not_isKCompact_closedBall_nonnegL2Cone⟩

end L2SeparationWitness

section WeaklyCompactCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `C` is nonempty and weakly compact, `B` is open, and `A + C ⊆ C + B`, then
`A ⊆ convexHull ℝ B`. -/
theorem radstrom_cancel_weaklyCompact_open {A B C : Set E} (hCne : C.Nonempty)
    (hCw : IsCompact (toWeakSpace ℝ E '' C)) (hBopen : IsOpen B) (hsub : A + C ⊆ C + B) :
    A ⊆ convexHull ℝ B := by
  intro a ha
  by_contra ha_not
  obtain ⟨xstar, hxstar⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ B)
    hBopen.convexHull ha_not
  let φ : WeakSpace ℝ E → ℝ := fun w ↦ (topDualPairing ℝ E).flip w xstar
  have hφ_cont : Continuous φ := WeakBilin.eval_continuous (topDualPairing ℝ E).flip xstar
  obtain ⟨w₀, ⟨c₀, hc₀C, rfl⟩, hmin⟩ :=
    hCw.exists_isMinOn (hCne.image (toWeakSpace ℝ E)) hφ_cont.continuousOn
  obtain ⟨c, hcC, b, hbB, hcb⟩ := Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀C))
  have hmin_le : xstar c₀ ≤ xstar c := hmin ⟨c, hcC, rfl⟩
  have hlt : xstar a < xstar b := hxstar b (subset_convexHull ℝ B hbB)
  have heq : xstar a + xstar c₀ = xstar c + xstar b := by
    rw [← map_add, ← map_add, hcb]
  linarith

/-- Every continuous linear functional in `K.strongDual` attains its minimum on any weakly
`K`-compact set `A`. -/
theorem exists_isMinOn_strongDual_of_isWeaklyKCompact {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) {xstar : StrongDual ℝ E} (hx : xstar ∈ K.strongDual) :
    ∃ a ∈ A, IsMinOn xstar A a :=
  hA.exists_isMinOn_of_mem_strongDual hx

/-- If `K` is solid, `C` is weakly `K`-compact, and `A + C ⊆ C + B + interior K`, then
`A ⊆ convexHull ℝ B + interior K`. -/
theorem radstrom_cancel_solid_weaklyKCompact {K : ProperCone ℝ E} {A B C : Set E}
    (hK : K.IsSolid) (hC : K.IsWeaklyKCompact C)
    (hsub : A + C ⊆ C + B + interior (K : Set E)) :
    A ⊆ convexHull ℝ B + interior (K : Set E) := by
  intro a ha
  by_contra ha_not
  have hS_open : IsOpen (convexHull ℝ B + interior (K : Set E)) := isOpen_interior.add_left
  have hS_conv : Convex ℝ (convexHull ℝ B + interior (K : Set E)) :=
    (convex_convexHull ℝ B).add K.convex.interior
  obtain ⟨xstar, hxstar⟩ := geometric_hahn_banach_point_open hS_conv hS_open ha_not
  obtain ⟨k₀, hk₀⟩ := hK.interior_nonempty
  obtain ⟨c₀, hc₀C⟩ := hC.nonempty
  obtain ⟨_, ⟨_, _, b₀, hb₀B, rfl⟩, _, _, _⟩ := Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀C))
  have hdual : xstar ∈ K.strongDual := by
    rw [ProperCone.mem_strongDual]
    intro k hk
    by_contra! hk_neg
    have hb₀k₀ : b₀ + k₀ ∈ convexHull ℝ B + interior (K : Set E) :=
      Set.add_mem_add (subset_convexHull ℝ B hb₀B) hk₀
    have hM : 0 < xstar b₀ + xstar k₀ - xstar a := by
      have hlt := hxstar (b₀ + k₀) hb₀k₀
      rw [map_add] at hlt
      linarith
    let t : ℝ := (xstar b₀ + xstar k₀ - xstar a) / (-xstar k)
    have ht : 0 < t := div_pos hM (neg_pos.mpr hk_neg)
    have hkt : k₀ + t • k ∈ interior (K : Set E) := by
      rw [← K.interior_add_cone_eq]
      exact Set.add_mem_add hk₀ (K.smul_mem hk ht.le)
    have hlt := hxstar (b₀ + (k₀ + t • k)) (Set.add_mem_add (subset_convexHull ℝ B hb₀B) hkt)
    have hval : xstar (b₀ + (k₀ + t • k)) = xstar a := by
      rw [map_add, map_add, map_smul, smul_eq_mul]
      have hmul : t * xstar k = -(xstar b₀ + xstar k₀ - xstar a) := by
        dsimp only [t]
        have hkne : xstar k ≠ 0 := hk_neg.ne
        field_simp
      linarith
    linarith
  obtain ⟨cbar, hcbarC, hcbar_min⟩ := hC.exists_isMinOn_of_mem_strongDual hdual
  obtain ⟨_, ⟨c, hcC, b, hbB, rfl⟩, k₁, hk₁, h_eq'⟩ :=
    Set.mem_add.mp (hsub (Set.add_mem_add ha hcbarC))
  dsimp only at h_eq'
  have hmin_le : xstar cbar ≤ xstar c := hcbar_min hcC
  have hlt : xstar a < xstar (b + k₁) :=
    hxstar (b + k₁) (Set.add_mem_add (subset_convexHull ℝ B hbB) hk₁)
  have heq : xstar a + xstar cbar = xstar c + xstar (b + k₁) := by
    rw [← map_add, ← map_add, ← h_eq', add_assoc]
  linarith

/-- If `C` is weakly `K`-compact, `B` is open, and `A + C ⊆ C + B + K`, then
`A ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_open_weaklyKCompact {K : ProperCone ℝ E} {A B C : Set E}
    (hC : K.IsWeaklyKCompact C) (hBopen : IsOpen B) (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  intro a ha
  by_contra ha_not
  have hS_open : IsOpen (convexHull ℝ B + (K : Set E)) := by
    rw [K.convexHull_add_cone_eq]
    exact hBopen.add_right.convexHull
  have hS_conv : Convex ℝ (convexHull ℝ B + (K : Set E)) :=
    (convex_convexHull ℝ B).add K.convex
  obtain ⟨xstar, hxstar⟩ := geometric_hahn_banach_point_open hS_conv hS_open ha_not
  obtain ⟨c₀, hc₀C⟩ := hC.nonempty
  obtain ⟨_, ⟨_, _, b₀, hb₀B, rfl⟩, _, _, _⟩ := Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀C))
  have hdual : xstar ∈ K.strongDual := by
    rw [ProperCone.mem_strongDual]
    intro k hk
    by_contra! hk_neg
    have hb₀_mem : b₀ + (0 : E) ∈ convexHull ℝ B + (K : Set E) :=
      Set.add_mem_add (subset_convexHull ℝ B hb₀B) K.zero_mem
    have hM : 0 < xstar b₀ - xstar a := by
      have hlt := hxstar (b₀ + 0) hb₀_mem
      simpa using hlt
    let t : ℝ := (xstar b₀ - xstar a) / (-xstar k)
    have ht : 0 < t := div_pos hM (neg_pos.mpr hk_neg)
    have hlt := hxstar (b₀ + t • k)
      (Set.add_mem_add (subset_convexHull ℝ B hb₀B) (K.smul_mem hk ht.le))
    have hval : xstar (b₀ + t • k) = xstar a := by
      rw [map_add, map_smul, smul_eq_mul]
      have hmul : t * xstar k = -(xstar b₀ - xstar a) := by
        dsimp only [t]
        have hkne : xstar k ≠ 0 := hk_neg.ne
        field_simp
      linarith
    linarith
  obtain ⟨cbar, hcbarC, hcbar_min⟩ := hC.exists_isMinOn_of_mem_strongDual hdual
  obtain ⟨_, ⟨c, hcC, b, hbB, rfl⟩, k, hk, h_eq⟩ :=
    Set.mem_add.mp (hsub (Set.add_mem_add ha hcbarC))
  dsimp only at h_eq
  have hmin_le : xstar cbar ≤ xstar c := hcbar_min hcC
  have hlt : xstar a < xstar (b + k) :=
    hxstar (b + k) (Set.add_mem_add (subset_convexHull ℝ B hbB) hk)
  have heq : xstar a + xstar cbar = xstar c + xstar (b + k) := by
    rw [← map_add, ← map_add, ← h_eq, add_assoc]
  linarith

/-- Contrapositive set-order invariance: if `C` is weakly `K`-compact, `B` is open and convex,
and `¬ A ⊆ B + K`, then `¬ A + C ⊆ C + B + K`. -/
theorem not_add_subset_add_cone_of_not_subset {K : ProperCone ℝ E} {A B C : Set E}
    (hC : K.IsWeaklyKCompact C) (hBopen : IsOpen B) (hBconv : Convex ℝ B)
    (hnot : ¬ A ⊆ B + (K : Set E)) : ¬ A + C ⊆ C + B + (K : Set E) := by
  intro hsub
  have hres := radstrom_cancel_open_weaklyKCompact hC hBopen hsub
  rw [hBconv.convexHull_eq] at hres
  exact hnot hres

/-- Pontryagin-difference conic cancellation: if `D` is weakly `K`-compact, `B` is open, and
`A + C ⊆ D + B + K`, then `A + C.pontryaginSub D ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_open_weaklyKCompact_pontryagin {K : ProperCone ℝ E} {A B C D : Set E}
    (hD : K.IsWeaklyKCompact D) (hBopen : IsOpen B) (hsub : A + C ⊆ D + B + (K : Set E)) :
    A + C.pontryaginSub D ⊆ convexHull ℝ B + (K : Set E) := by
  have hsub' : (A + C.pontryaginSub D) + D ⊆ D + B + (K : Set E) := by
    calc
      (A + C.pontryaginSub D) + D = A + (D + C.pontryaginSub D) := by
        rw [add_assoc, add_comm (C.pontryaginSub D) D]
      _ ⊆ A + C := Set.add_subset_add_left (Set.add_pontryaginSub_subset C D)
      _ ⊆ D + B + (K : Set E) := hsub
  exact radstrom_cancel_open_weaklyKCompact hD hBopen hsub'

/-- When `D ⊆ C`, `radstrom_cancel_open_weaklyKCompact_pontryagin` recovers
`A ⊆ convexHull ℝ B + K` directly via `0 ∈ C.pontryaginSub D`. -/
theorem radstrom_cancel_open_weaklyKCompact_of_pontryagin {K : ProperCone ℝ E} {A B C D : Set E}
    (hD : K.IsWeaklyKCompact D) (hBopen : IsOpen B) (hDC : D ⊆ C)
    (hsub : A + C ⊆ D + B + (K : Set E)) : A ⊆ convexHull ℝ B + (K : Set E) := by
  have h0 : (0 : E) ∈ C.pontryaginSub D := Set.zero_mem_pontryaginSub_iff.mpr hDC
  have hres := radstrom_cancel_open_weaklyKCompact_pontryagin hD hBopen hsub
  intro a ha
  simpa only [add_zero] using hres (Set.add_mem_add ha h0)

end WeaklyCompactCancellation

section PontryaginRemark

/-- Membership `0 ∈ C.pontryaginSub D` is equivalent to `D ⊆ C`. -/
theorem zero_mem_pontryaginSub_iff_subset {E : Type*} [AddMonoid E] {C D : Set E} :
    (0 : E) ∈ C.pontryaginSub D ↔ D ⊆ C :=
  Set.zero_mem_pontryaginSub_iff

end PontryaginRemark

section InteriorRemark

/-- If `B` is `K`-convex, then `convexHull ℝ B + interior K = B + interior K`. -/
theorem convexHull_add_interior_eq_of_isKConvex {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [ContinuousAdd E] [Module ℝ E] {K : ProperCone ℝ E} {B : Set E}
    (hB : K.IsKConvex B) :
    convexHull ℝ B + interior (K : Set E) = B + interior (K : Set E) :=
  hB.convexHull_add_interior_eq

/-- If `A ⊆ B + interior K`, then `A + C ⊆ C + B + interior K` for any set `C`. -/
theorem add_subset_add_interior_of_subset {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] {K : ProperCone ℝ E} {A B C : Set E} (h : A ⊆ B + interior (K : Set E)) :
    A + C ⊆ C + B + interior (K : Set E) := by
  calc
    A + C ⊆ (B + interior (K : Set E)) + C := Set.add_subset_add_right h
    _ = C + (B + interior (K : Set E)) := add_comm _ _
    _ = C + B + interior (K : Set E) := (add_assoc C B _).symm

end InteriorRemark

/-! ### Planar ray counterexample to dropping `convexHull` -/

section Counterexample

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` relative to `ProperCone.planarRay` showing that
`convexHull ℝ B` cannot be replaced by `B` in `radstrom_cancel_open_weaklyKCompact`. -/
theorem planarRay_counterexample_drop_convexHull :
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := ProperCone.planarRay
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {(0 : EuclideanSpace ℝ (Fin 2))}
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(1 : ℝ), 2], !₂[2, 1]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {!₂[(0 : ℝ), -1], !₂[-2, 1]} + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10)
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ K.IsWeaklyKCompact C ∧ IsOpen B ∧
      A + C ⊆ C + B + (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      A ⊆ convexHull ℝ B + (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ A ⊆ B + (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro K A C B
  have hAne : A.Nonempty := ⟨0, rfl⟩
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10) :=
    Metric.mem_ball_self (by norm_num)
  have hB1 : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ B := by
    simpa [B] using Set.add_mem_add (Set.mem_insert _ _) h0_ball
  have hB2 : (!₂[(-2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ B := by
    simpa [B] using Set.add_mem_add (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h0_ball
  have hBne : B.Nonempty := ⟨!₂[0, -1], hB1⟩
  have hCne : C.Nonempty := ⟨!₂[1, 2], Set.mem_insert _ _⟩
  have hCK : K.IsWeaklyKCompact C := by
    have hfin : C.Finite := Set.Finite.insert _ (Set.finite_singleton _)
    exact (hfin.isCompact.isKCompact K hCne).isWeaklyKCompact
  have hBopen : IsOpen B := Metric.isOpen_ball.add_left
  have hk10 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    change (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.planarRay
    rw [ProperCone.mem_planarRay_iff]
    norm_num
  have hsub : A + C ⊆ C + B + (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro x ⟨a, ha, c, hc, rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp ha, zero_add]
    rcases hc with rfl | rfl
    · refine ⟨!₂[2, 1] + !₂[-2, 1],
        Set.add_mem_add (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hB2, !₂[1, 0], hk10, ?_⟩
      ext i; fin_cases i <;> norm_num
    · refine ⟨!₂[1, 2] + !₂[0, -1],
        Set.add_mem_add (Set.mem_insert _ _) hB1, !₂[1, 0], hk10, ?_⟩
      ext i; fin_cases i <;> norm_num
  have hconv : A ⊆ convexHull ℝ B + (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro a ha
    rw [Set.mem_singleton_iff.mp ha]
    have hmid : (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ B := by
      have hseg : (1 / 2 : ℝ) • (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) +
          (1 / 2 : ℝ) • (!₂[(-2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ B :=
        segment_subset_convexHull hB1 hB2
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have heq : (1 / 2 : ℝ) • (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) +
          (1 / 2 : ℝ) • (!₂[(-2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-1, 0] := by
        ext i; fin_cases i <;> norm_num
      rwa [heq] at hseg
    refine ⟨!₂[-1, 0], hmid, !₂[1, 0], hk10, ?_⟩
    ext i; fin_cases i <;> norm_num
  have hnot : ¬ A ⊆ B + (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h0
    obtain ⟨_, ⟨p, hp, u, hu, rfl⟩, k, hk, hsum⟩ := Set.mem_add.mp (h0 rfl)
    change k ∈ ProperCone.planarRay at hk
    rw [ProperCone.mem_planarRay_iff] at hk
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hcoord : p.ofLp 1 + u.ofLp 1 + k.ofLp 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hsum
      simpa using this
    have hu_sq : (u.ofLp 1) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0)]
    have hnorm_sq : ‖u‖ ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
    rcases hp with rfl | rfl
    · have hp1 : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = -1 := rfl
      have hu1 : u.ofLp 1 = 1 := by linarith [hk.2, hp1]
      rw [hu1] at hu_sq
      linarith
    · have hp1 : (!₂[(-2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 1 := rfl
      have hu1 : u.ofLp 1 = -1 := by linarith [hk.2, hp1]
      rw [hu1] at hu_sq
      linarith
  exact ⟨hAne, hBne, hCne, hCK, hBopen, hsub, hconv, hnot⟩

end Counterexample

/-! ### Gerstewitz scalarization attainment and nonconvex cancellation -/

section GerstewitzCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isOpen_compl_image_sub_cone (K : ProperCone ℝ E) (e : E) (r : ℝ) :
    IsOpen ((toWeakSpace ℝ E '' ({r • e} - (K : Set E)))ᶜ) := by
  refine isOpen_compl_iff.mpr ?_
  have hconv : Convex ℝ ({r • e} - (K : Set E)) := (convex_singleton (r • e)).sub K.convex
  have hcl : IsClosed ({r • e} - (K : Set E)) := by
    have heq : ({r • e} - (K : Set E)) = (fun x : E ↦ r • e - x) ⁻¹' (K : Set E) := by
      ext x
      rw [← K.mem_gerstewitzSet_iff_mem_sub, ProperCone.mem_gerstewitzSet_iff]
      rfl
    rw [heq]
    exact K.isClosed.preimage (continuous_const.sub continuous_id)
  rw [← closure_eq_iff_isClosed, ← hconv.toWeakSpace_closure ℝ, hcl.closure_eq]

private lemma mem_preimage_compl_image_sub_cone {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) (r : ℝ) (x : E) :
    x ∈ toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' ({r • e} - (K : Set E)))ᶜ ↔
      r < K.gerstewitz e x := by
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
    (toWeakSpace ℝ E).injective.eq_iff, exists_eq_right]
  rw [← K.sublevel_gerstewitz_eq hK he r, Set.mem_ofPred_eq, not_le]

private lemma bddBelow_gerstewitz_of_isWeaklyKCompact {K : ProperCone ℝ E} {A : Set E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (hA : K.IsWeaklyKCompact A) :
    BddBelow (K.gerstewitz e '' A) := by
  let U : ℤ → Set (WeakSpace ℝ E) := fun n ↦
    (toWeakSpace ℝ E '' ({(n : ℝ) • e} - (K : Set E)))ᶜ
  have hcov : A ⊆ ⋃ n : ℤ, ((toWeakSpace ℝ E ⁻¹' U n) + (K : Set E)) := fun a _ ↦ by
    refine Set.mem_iUnion.mpr ⟨Int.floor (K.gerstewitz e a) - 1, a, ?_, 0, K.zero_mem,
      add_zero a⟩
    rw [mem_preimage_compl_image_sub_cone hK he]
    push_cast
    linarith [Int.floor_le (K.gerstewitz e a)]
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed
    (fun n : ℤ ↦ isOpen_compl_image_sub_cone K e (n : ℝ)) hcov
  have htne : t.Nonempty :=
    let ⟨_, ha⟩ := hA.nonempty; let ⟨n, hnt, _⟩ := Set.mem_iUnion₂.mp (ht ha); ⟨n, hnt⟩
  refine ⟨(t.min' htne : ℝ), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨n, hnt, y, hy, k, hk, hyka⟩ := Set.mem_iUnion₂.mp (ht ha)
  have hyn : (n : ℝ) < K.gerstewitz e y :=
    (mem_preimage_compl_image_sub_cone hK he n y).mp hy
  have hmn : (t.min' htne : ℝ) ≤ n := Int.cast_le.mpr (Finset.min'_le t n hnt)
  have hmono : K.gerstewitz e y ≤ K.gerstewitz e a :=
    K.gerstewitz_mono hK he (by dsimp only at hyka; rw [← hyka, add_sub_cancel_left]; exact hk)
  linarith

/-- Structural properties of the Gerstewitz functional `K.gerstewitz e` (`K ≠ ⊤`,
`e ∈ interior K`): continuity, sublinearity, strict `(interior K)`-monotonicity,
`K`-monotonicity, closed/open sublevel characterizations, and translation invariance along `e`. -/
theorem gerstewitz_properties {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) :
    Continuous (K.gerstewitz e) ∧
      K.gerstewitz e 0 = 0 ∧
      (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, K.gerstewitz e (c • x) = c * K.gerstewitz e x) ∧
      (∀ x y : E, K.gerstewitz e (x + y) ≤ K.gerstewitz e x + K.gerstewitz e y) ∧
      (∀ ⦃x y : E⦄, y - x ∈ interior (K : Set E) → K.gerstewitz e x < K.gerstewitz e y) ∧
      (∀ ⦃x y : E⦄, y - x ∈ K → K.gerstewitz e x ≤ K.gerstewitz e y) ∧
      (∀ r : ℝ, {u : E | K.gerstewitz e u ≤ r} = {r • e} - (K : Set E)) ∧
      (∀ r : ℝ, {u : E | K.gerstewitz e u < r} = {r • e} - interior (K : Set E)) ∧
      (∀ (x : E) (r : ℝ), K.gerstewitz e (x + r • e) = K.gerstewitz e x + r) :=
  ⟨K.continuous_gerstewitz hK he, K.gerstewitz_zero hK he,
    fun _ hc x ↦ K.gerstewitz_smul_of_nonneg hK he hc x, K.gerstewitz_add_le hK he,
    fun _ _ h ↦ K.gerstewitz_strictMono_interior hK he h,
    fun _ _ h ↦ K.gerstewitz_mono hK he h,
    K.sublevel_gerstewitz_eq hK he, K.strictSublevel_gerstewitz_eq hK he,
    K.gerstewitz_add_smul hK he⟩

/-- Salient-cone specialization of `gerstewitz_properties` in any nontrivial real normed space. -/
theorem gerstewitz_properties_of_isSalient [Nontrivial E] {K : ProperCone ℝ E} {e : E}
    (hK : K.IsSalient) (he : e ∈ interior (K : Set E)) :
    Continuous (K.gerstewitz e) ∧
      K.gerstewitz e 0 = 0 ∧
      (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, K.gerstewitz e (c • x) = c * K.gerstewitz e x) ∧
      (∀ x y : E, K.gerstewitz e (x + y) ≤ K.gerstewitz e x + K.gerstewitz e y) ∧
      (∀ ⦃x y : E⦄, y - x ∈ interior (K : Set E) → K.gerstewitz e x < K.gerstewitz e y) ∧
      (∀ ⦃x y : E⦄, y - x ∈ K → K.gerstewitz e x ≤ K.gerstewitz e y) ∧
      (∀ r : ℝ, {u : E | K.gerstewitz e u ≤ r} = {r • e} - (K : Set E)) ∧
      (∀ r : ℝ, {u : E | K.gerstewitz e u < r} = {r • e} - interior (K : Set E)) ∧
      (∀ (x : E) (r : ℝ), K.gerstewitz e (x + r • e) = K.gerstewitz e x + r) :=
  gerstewitz_properties (K.ne_top_of_isSalient hK) he

/-- Every Gerstewitz scalarizing functional `K.gerstewitz e` (`K ≠ ⊤`, `e ∈ interior K`) attains
its minimum on any weakly `K`-compact set `A`. -/
theorem exists_isMinOn_gerstewitz_of_isWeaklyKCompact {K : ProperCone ℝ E} {A : Set E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) (hA : K.IsWeaklyKCompact A) :
    ∃ a ∈ A, IsMinOn (K.gerstewitz e) A a := by
  have hbdd : BddBelow (K.gerstewitz e '' A) :=
    bddBelow_gerstewitz_of_isWeaklyKCompact hK he hA
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = sInf (K.gerstewitz e '' A) := ⟨_, rfl⟩
  by_contra hno
  push Not at hno
  have hgt : ∀ a ∈ A, α < K.gerstewitz e a := fun a ha ↦
    lt_of_le_of_ne (hα ▸ csInf_le hbdd ⟨a, ha, rfl⟩) fun heq ↦
      hno a ha fun b hb ↦ heq ▸ hα ▸ csInf_le hbdd ⟨b, hb, rfl⟩
  let V : {β : ℝ // α < β} → Set (WeakSpace ℝ E) := fun β ↦
    (toWeakSpace ℝ E '' ({β.1 • e} - (K : Set E)))ᶜ
  have hcov : A ⊆ ⋃ β : {β : ℝ // α < β}, ((toWeakSpace ℝ E ⁻¹' V β) + (K : Set E)) := by
    intro a ha
    have ha' := hgt a ha
    refine Set.mem_iUnion.mpr ⟨⟨(α + K.gerstewitz e a) / 2, by linarith⟩, a, ?_, 0, K.zero_mem,
      add_zero a⟩
    rw [mem_preimage_compl_image_sub_cone hK he]
    dsimp only
    linarith
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed
    (fun β : {β : ℝ // α < β} ↦ isOpen_compl_image_sub_cone K e β.1) hcov
  have htne : t.Nonempty :=
    let ⟨_, ha⟩ := hA.nonempty; let ⟨β, hβt, _⟩ := Set.mem_iUnion₂.mp (ht ha); ⟨β, hβt⟩
  obtain ⟨β₀, hβ₀_eq⟩ : ∃ β₀ : ℝ, β₀ = t.inf' htne Subtype.val := ⟨_, rfl⟩
  have hαβ₀ : α < β₀ := by
    rw [hβ₀_eq]
    exact (Finset.lt_inf'_iff htne).mpr fun β _ ↦ β.2
  have hle_all : ∀ a ∈ A, β₀ ≤ K.gerstewitz e a := by
    intro a ha
    obtain ⟨β, hβt, y, hy, k, hk, hyka⟩ := Set.mem_iUnion₂.mp (ht ha)
    have hβ₀β : β₀ ≤ β.1 := hβ₀_eq ▸ Finset.inf'_le Subtype.val hβt
    have hyβ : β.1 < K.gerstewitz e y :=
      (mem_preimage_compl_image_sub_cone hK he β.1 y).mp hy
    have hmono : K.gerstewitz e y ≤ K.gerstewitz e a :=
      K.gerstewitz_mono hK he (by dsimp only at hyka; rw [← hyka, add_sub_cancel_left]; exact hk)
    linarith
  have hβ₀_le : β₀ ≤ α := by
    rw [hα]
    exact le_csInf (hA.nonempty.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hle_all a ha)
  linarith

/-- For a salient proper cone `K` in a nontrivial real normed space, `K.gerstewitz e`
(`e ∈ interior K`) attains its minimum on any weakly `K`-compact set `A`. -/
theorem exists_isMinOn_gerstewitz_of_isSalient [Nontrivial E] {K : ProperCone ℝ E} {A : Set E}
    {e : E} (hK : K.IsSalient) (he : e ∈ interior (K : Set E)) (hA : K.IsWeaklyKCompact A) :
    ∃ a ∈ A, IsMinOn (K.gerstewitz e) A a :=
  exists_isMinOn_gerstewitz_of_isWeaklyKCompact (K.ne_top_of_isSalient hK) he hA

/-- Nonconvex conic cancellation via Gerstewitz scalarization: if `B` is `K`-compact,
`e ∈ interior K`, and `¬ A ⊆ B + K`, then there exists `ρ > 0` such that no weakly `K`-compact
set `C ⊆ ({ρ • e} - K) ∩ ({-(ρ • e)} + K)` satisfies `A + C ⊆ C + B + K`. -/
theorem radstrom_cancel_gerstewitz {K : ProperCone ℝ E} {A B : Set E} {e : E}
    (hB : K.IsKCompact B) (he : e ∈ interior (K : Set E)) (hnot : ¬ A ⊆ B + (K : Set E)) :
    ∃ ρ > (0 : ℝ), ∀ C : Set E, K.IsWeaklyKCompact C →
      C ⊆ ({ρ • e} - (K : Set E)) ∩ ({-(ρ • e)} + (K : Set E)) →
      ¬ (A + C ⊆ C + B + (K : Set E)) := by
  rw [Set.not_subset] at hnot
  obtain ⟨a, haA, ha_not⟩ := hnot
  have hK : K ≠ ⊤ := by
    intro htop
    obtain ⟨b₀, hb₀B⟩ := hB.nonempty
    apply ha_not
    refine ⟨b₀, hb₀B, a - b₀, ?_, add_sub_cancel b₀ a⟩
    rw [htop]
    trivial
  have hBw : K.IsWeaklyKCompact ((-a) +ᵥ B) := hB.isWeaklyKCompact.vadd (-a)
  obtain ⟨bbar, hbbar_mem, hbbar_min⟩ := exists_isMinOn_gerstewitz_of_isWeaklyKCompact hK he hBw
  have hbbar_pos : 0 < K.gerstewitz e bbar := by
    by_contra! hle
    have hneg : -bbar ∈ K := by
      simpa using (K.gerstewitz_le_iff hK he).mp hle
    obtain ⟨b, hbB, hbeq⟩ := Set.mem_vadd_set.mp hbbar_mem
    have hbeq' : -a + b = bbar := hbeq
    have hmemK : a - b ∈ K := by
      rwa [show a - b = -bbar by rw [← hbeq']; abel]
    exact ha_not ⟨b, hbB, a - b, hmemK, add_sub_cancel b a⟩
  let ε : ℝ := K.gerstewitz e bbar / 2
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ, hρ_pos, fun C hC hCsub hsub ↦ ?_⟩
  have hC_pos : ∀ c ∈ C, K.gerstewitz e c ≤ ρ := fun c hc ↦ by
    have hmem := (hCsub hc).1
    rw [← K.mem_gerstewitzSet_iff_mem_sub, ProperCone.mem_gerstewitzSet_iff] at hmem
    exact (K.gerstewitz_le_iff hK he).mpr hmem
  have hC_neg : ∀ c ∈ C, K.gerstewitz e (-c) ≤ ρ := fun c hc ↦ by
    obtain ⟨_, rfl, k, hk, hck⟩ := Set.mem_add.mp (hCsub hc).2
    have hck' : -(ρ • e) + k = c := hck
    refine (K.gerstewitz_le_iff hK he).mpr ?_
    rwa [show ρ • e - -c = k by rw [← hck']; abel]
  obtain ⟨cbar, hcbarC, hcbar_min⟩ := exists_isMinOn_gerstewitz_of_isWeaklyKCompact hK he hC
  obtain ⟨_, ⟨c, hcC, b, hbB, rfl⟩, k, hk, hsum⟩ :=
    Set.mem_add.mp (hsub (Set.add_mem_add haA hcbarC))
  have hsum' : c + b + k = a + cbar := hsum
  let b' : E := -a + b
  have hb' : b' ∈ (-a) +ᵥ B := Set.vadd_mem_vadd_set hbB
  have hb'_gt : ε < K.gerstewitz e b' := by
    have hle : K.gerstewitz e bbar ≤ K.gerstewitz e b' := hbbar_min hb'
    dsimp only [ε]
    linarith
  have hk_eq : cbar - (c + b') = k := by
    dsimp only [b']
    rw [sub_eq_iff_eq_add]
    calc
      cbar = (a + cbar) - a := (add_sub_cancel_left a cbar).symm
      _ = (c + b + k) - a := by rw [hsum']
      _ = k + (c + (-a + b)) := by abel
  have hmono : K.gerstewitz e (c + b') ≤ K.gerstewitz e cbar :=
    K.gerstewitz_mono hK he (hk_eq ▸ hk)
  have hsubadd : K.gerstewitz e b' ≤ K.gerstewitz e (-c) + K.gerstewitz e (c + b') := by
    have h := K.gerstewitz_add_le hK he (-c) (c + b')
    rwa [neg_add_cancel_left] at h
  have hcbar_le : K.gerstewitz e cbar ≤ K.gerstewitz e c := hcbar_min hcC
  have hc_le : K.gerstewitz e c ≤ ρ := hC_pos c hcC
  have hnegc_le : K.gerstewitz e (-c) ≤ ρ := hC_neg c hcC
  have h2ρ : ε = 2 * ρ := by dsimp only [ρ]; ring
  linarith

end GerstewitzCancellation

end Papers.arxiv_2307_07185
