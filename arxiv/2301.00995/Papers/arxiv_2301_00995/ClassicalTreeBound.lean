module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.ClassicalTree
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8: Classical hardness of sampling `pmmajmod_p` — explicit bounds

This module proves the conditional error bound (`prob_cond_wrong_ge_of_good`, Claim 8.7 core),
the `y`-fixedness cardinality bound (`card_testTF_le`, Claim 8.8), the minimal-forest Chernoff
bound (`prob_targetDist_testTM_le`, Claim 8.9), and the explicit non-asymptotic TVD lower bound
(`thm_classical_LB_tree_explicit`) for both `pmmajmod` (`extra = 0`) and `pmmajmodOdd`
(`extra = 1`).
-/

namespace Papers.arxiv_2301_00995

public section

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

private theorem pmf_toOuterMeasure_univ {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| by
    simpa [pmf_toOuterMeasure_univ] using μ.toOuterMeasure.mono (Set.subset_univ S)

private theorem pi_toOuterMeasure_ge_of_cond {ι : Type*} [Fintype ι]
    (p : ι → PMF Bool) (P : ι → Prop) [DecidablePred P] (E : Set (ι → Bool)) (bound : ℝ)
    (h : ∀ y : ({i : ι // ¬ P i} → Bool),
      bound ≤ ((Cslib.Probability.PMF.pi (fun i : {i : ι // P i} => p i.1)).toOuterMeasure
        {xS | (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).symm (xS, y) ∈ E}).toReal) :
    bound ≤ ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let πS := Cslib.Probability.PMF.pi (fun i : {i : ι // P i} => p i.1)
  let πSc := Cslib.Probability.PMF.pi (fun i : {i : ι // ¬ P i} => p i.1)
  have hfac : ∀ x : ι → Bool,
      (Cslib.Probability.PMF.pi p x).toReal = (πS (e x).1).toReal * (πSc (e x).2).toReal := by
    intro x
    simp only [Cslib.Probability.PMF.pi_apply, πS, πSc, ENNReal.toReal_prod]
    rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => (p i (x i)).toReal)]
    rfl
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum_eq : ∑ x : ι → Bool, (if x ∈ E then (Cslib.Probability.PMF.pi p x).toReal else 0) =
      ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal *
        (πS.toOuterMeasure {xS | e.symm (xS, y) ∈ E}).toReal := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xS _ => ?_
    rw [hfac (e.symm (xS, y)), e.apply_symm_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [hsum_eq]
  calc bound = ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal * bound := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    _ ≤ ∑ y : {i : ι // ¬ P i} → Bool, (πSc y).toReal *
          (πS.toOuterMeasure {xS | e.symm (xS, y) ∈ E}).toReal :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) ENNReal.toReal_nonneg

/-! ### Block evaluation, `y`-fixedness, and statistical test for `ForestDecomposition` -/

namespace ForestDecomposition

variable {ℓ m extra : ℕ} {f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool}
  (D : ForestDecomposition f)

/-- Combine `w : Fin D.s → Bool` and `y : {k : Fin ℓ // k ∉ D.wSet} → Bool` into `Fin ℓ → Bool`. -/
@[expose] noncomputable def combine (w : Fin D.s → Bool)
    (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) : Fin ℓ → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun k => k ∈ D.wSet) (fun _ => Bool)).symm
    (fun k =>
      let i : Fin D.s := (Finset.mem_map.mp k.2).choose
      w i, y)

/-- Equivalence between `Fin ℓ → Bool` and
`(Fin D.s → Bool) × ({k : Fin ℓ // k ∉ D.wSet} → Bool)`. -/
@[expose] noncomputable def inputEquiv :
    (Fin ℓ → Bool) ≃ (Fin D.s → Bool) × ({k : Fin ℓ // k ∉ D.wSet} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun k => k ∈ D.wSet) (fun _ => Bool)).trans
    (Equiv.prodCongr
      ((Equiv.ofBijective (fun i : Fin D.s => (⟨D.wIdx i,
        Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩ :
          {k : Fin ℓ // k ∈ D.wSet}))
        ⟨fun a b h => D.wIdx.injective (congrArg Subtype.val h),
         fun ⟨k, hk⟩ => by
           rcases Finset.mem_map.mp hk with ⟨i, _, rfl⟩
           exact ⟨i, rfl⟩⟩).arrowCongr (Equiv.refl Bool)).symm
      (Equiv.refl _))

theorem inputEquiv_symm_wIdx (w : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (i : Fin D.s) : D.inputEquiv.symm (w, y) (D.wIdx i) = w i := by
  have hmem : D.wIdx i ∈ D.wSet := Finset.mem_map_of_mem _ (Finset.mem_univ i)
  simp only [inputEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.symm_symm, Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply,
    Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte,
    Equiv.arrowCongr_apply]
  simp only [Function.comp_apply, Equiv.refl_apply]
  exact congrArg w ((Equiv.symm_apply_eq _).mpr rfl)

theorem inputEquiv_symm_notMem (w : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    {k : Fin ℓ} (hk : k ∉ D.wSet) :
    D.inputEquiv.symm (w, y) k = y ⟨k, hk⟩ := by
  simp only [inputEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.symm_symm, Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply,
    Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hk, ↓reduceDIte]

/-- Output edge bits `d : Fin m → Bool` of a string `z : Fin (2 * m + extra + 1) → Bool`. -/
@[expose] def outEdge (z : Fin (2 * m + extra + 1) → Bool) : Fin m → Bool :=
  fun v => z (treeEdgeWire m extra v)

theorem outEdge_eq (z : Fin (2 * m + extra + 1) → Bool) (v : Fin m) :
    outEdge z v = z (treeEdgeWire m extra v) := rfl

/-- Output vertex bits `x : Fin m → Bool` of a string `z : Fin (2 * m + extra + 1) → Bool`. -/
@[expose] def outVert (z : Fin (2 * m + extra + 1) → Bool) : Fin m → Bool :=
  fun v => z (treeVertexWire m extra v)

theorem outVert_eq (z : Fin (2 * m + extra + 1) → Bool) (v : Fin m) :
    outVert z v = z (treeVertexWire m extra v) := rfl

/-- Evaluate a single-bit forest assignment `g_i(b, y)` on `D.verts i`. -/
@[expose] noncomputable def evalBlock (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (_i : Fin D.s) (bit : Bool) (v : Fin m) : Bool × Bool :=
  let u := D.inputEquiv.symm (fun _ => bit, y)
  (f u (treeEdgeWire m extra v), f u (treeVertexWire m extra v))

theorem eval_wire_eq_of_no_wDep (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (o : Fin (2 * m + extra + 1)) (hno : ∀ i : Fin D.s, D.wIdx i ∉ depInputs f o)
    (w₁ w₂ : Fin D.s → Bool) :
    f (D.inputEquiv.symm (w₁, y)) o = f (D.inputEquiv.symm (w₂, y)) o := by
  refine eq_of_agree_depInputs f o fun k hk => ?_
  by_cases hkw : k ∈ D.wSet
  · rcases Finset.mem_map.mp hkw with ⟨i, _, rfl⟩
    exact absurd hk (hno i)
  · rw [D.inputEquiv_symm_notMem w₁ y hkw, D.inputEquiv_symm_notMem w₂ y hkw]

theorem eval_block_eq (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (i : Fin D.s) (w : Fin D.s → Bool) {v : Fin m} (hv : v ∈ D.verts i) :
    (f (D.inputEquiv.symm (w, y)) (treeEdgeWire m extra v),
     f (D.inputEquiv.symm (w, y)) (treeVertexWire m extra v)) =
      D.evalBlock y i (w i) v := by
  have heq_wire : ∀ (o : Fin (2 * m + extra + 1)),
      (∀ j : Fin D.s, j ≠ i → D.wIdx j ∉ depInputs f o) →
      f (D.inputEquiv.symm (w, y)) o = f (D.inputEquiv.symm (fun _ => w i, y)) o := by
    intro o hno
    refine eq_of_agree_depInputs f o fun k hk => ?_
    by_cases hkw : k ∈ D.wSet
    · rcases Finset.mem_map.mp hkw with ⟨j, _, rfl⟩
      by_cases hji : j = i
      · subst hji; rw [D.inputEquiv_symm_wIdx, D.inputEquiv_symm_wIdx]
      · exact absurd hk (hno j hji)
    · rw [D.inputEquiv_symm_notMem w y hkw, D.inputEquiv_symm_notMem _ y hkw]
  exact Prod.ext
    (heq_wire _ fun j hji => (D.no_cross_dep j i hji v hv).1)
    (heq_wire _ fun j hji => (D.no_cross_dep j i hji v hv).2)

/-- Block `i` is `y`-fixed if its edge and vertex outputs on `D.verts i` do not depend on `w_i`. -/
@[expose] def isYFixed (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (i : Fin D.s) : Prop :=
  ∀ v ∈ D.verts i, D.evalBlock y i false v = D.evalBlock y i true v

noncomputable instance (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (i : Fin D.s) :
    Decidable (D.isYFixed y i) :=
  Classical.propDecidable _

/-- Number of `y`-fixed blocks. -/
@[expose] noncomputable def numYFixed (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin D.s => D.isYFixed y i).card

theorem numYFixed_eq (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) :
    D.numYFixed y = (Finset.univ.filter fun i : Fin D.s => D.isYFixed y i).card := rfl

/-- Predicate that forest `i` is minimal for output string `z`. -/
@[expose] def isBlockMinimal (z : Fin (2 * m + extra + 1) → Bool) (i : Fin D.s) : Prop :=
  vertexSetSum (outEdge z) (outVert z) (D.verts i) = -((D.verts i).card : ℤ)

instance (z : Fin (2 * m + extra + 1) → Bool) (i : Fin D.s) :
    Decidable (D.isBlockMinimal z i) :=
  inferInstanceAs (Decidable (_ = _))

/-- Test set `T_M`: strings with at most `N_M` minimal forests. -/
@[expose] def testTM (N_M : ℕ) : Finset (Fin (2 * m + extra + 1) → Bool) :=
  Finset.univ.filter fun z => (Finset.univ.filter fun i : Fin D.s => D.isBlockMinimal z i).card ≤
    N_M

/-- Test set `T_F`: outputs reachable from some `(w, y)` with at least `N_F` `y`-fixed blocks. -/
@[expose] noncomputable def testTF (N_F : ℕ) : Finset (Fin (2 * m + extra + 1) → Bool) :=
  Finset.univ.filter fun z =>
    ∃ (w : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.wSet} → Bool),
      f (D.inputEquiv.symm (w, y)) = z ∧ N_F ≤ D.numYFixed y

/-- Signed contribution of forest `i` to `pmmajmodSum` for fixed `y` and bit `bit`. -/
@[expose] noncomputable def blockSum (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (i : Fin D.s) (bit : Bool) : ℤ :=
  let z := f (D.inputEquiv.symm (fun _ => bit, y))
  vertexSetSum (outEdge z) (outVert z) (D.verts i)

/-- Vertex Hamming weight contribution of forest `i` for fixed `y` and bit `bit`. -/
@[expose] noncomputable def blockVertHW (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (i : Fin D.s) (bit : Bool) : ℤ :=
  ∑ v ∈ D.verts i, ((D.evalBlock y i bit v).2.toNat : ℤ)

/-- For fixed `y`, `blockSum y i (w i)` equals `vertexSetSum` of `f(w, y)` on `D.verts i`. -/
theorem vertexSetSum_eval_eq_blockSum (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (w : Fin D.s → Bool) (i : Fin D.s) :
    vertexSetSum (outEdge (f (D.inputEquiv.symm (w, y))))
      (outVert (f (D.inputEquiv.symm (w, y)))) (D.verts i) =
    D.blockSum y i (w i) := by
  unfold blockSum; simp only [vertexSetSum_eq]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hveq := D.eval_block_eq y i w hv
  have hxv : outVert (f (D.inputEquiv.symm (w, y))) v =
      outVert (f (D.inputEquiv.symm (fun _ => w i, y))) v := congrArg Prod.snd hveq
  rw [hxv]
  rcases Finset.mem_biUnion.mp hv with ⟨r, hrR, hvr⟩
  have hrF := Finset.mem_Ico.mp (D.roots_subset i hrR)
  have hpar : treePathParity (outEdge (f (D.inputEquiv.symm (w, y)))) v =
      treePathParity (outEdge (f (D.inputEquiv.symm (fun _ => w i, y)))) v := by
    refine treePathParity_smallTree_congr hrF.1 (lt_min_iff.mp hrF.2).2 ?_ ?_ hvr
    · intro j hj
      exact D.eval_wire_eq_of_no_wDep y (treeEdgeWire m extra j)
        (fun l => (D.no_dep_top l j hj).1) w (fun _ => w i)
    · intro j hj
      exact congrArg Prod.fst (D.eval_block_eq y i w (Finset.mem_biUnion.mpr ⟨r, hrR, hj⟩))
  rw [hpar]

/-- Key consequence of Claim 8.6: if block `i` is NOT `y`-fixed and reaches its minimal value
for at least one of `bit ∈ {false, true}`, then `blockSum y i false ≠ blockSum y i true`. -/
theorem blockSum_ne_of_not_yFixed_of_min (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (i : Fin D.s)
    (hnf : ¬ D.isYFixed y i)
    (hmin : ∃ bit : Bool, D.blockSum y i bit = -((D.verts i).card : ℤ)) :
    D.blockSum y i false ≠ D.blockSum y i true := by
  intro heq
  obtain ⟨bit, hbit⟩ := hmin
  have hfalse : D.blockSum y i false = -((D.verts i).card : ℤ) := by
    cases bit
    · exact hbit
    · exact heq.trans hbit
  have htrue : D.blockSum y i true = -((D.verts i).card : ℤ) := heq.symm.trans hfalse
  have hchar0 := (claim_unique_min_forest (D.roots i) (D.roots_subset i)
    (outEdge (f (D.inputEquiv.symm (fun _ => false, y))))
    (outVert (f (D.inputEquiv.symm (fun _ => false, y))))).mp hfalse
  have hchar1 := (claim_unique_min_forest (D.roots i) (D.roots_subset i)
    (outEdge (f (D.inputEquiv.symm (fun _ => true, y))))
    (outVert (f (D.inputEquiv.symm (fun _ => true, y))))).mp htrue
  have htop_eq : ∀ j : Fin m, j.1 < D.K →
      outEdge (f (D.inputEquiv.symm (fun _ => false, y))) j =
      outEdge (f (D.inputEquiv.symm (fun _ => true, y))) j := by
    intro j hj
    exact D.eval_wire_eq_of_no_wDep y (treeEdgeWire m extra j)
      (fun l => (D.no_dep_top l j hj).1) _ _
  refine hnf fun v hv => ?_
  obtain ⟨hx0, hd0⟩ := hchar0 v hv
  obtain ⟨hx1, hd1⟩ := hchar1 v hv
  refine Prod.ext ?_ (hx0.trans hx1.symm)
  change outEdge (f (D.inputEquiv.symm (fun _ => false, y))) v =
    outEdge (f (D.inputEquiv.symm (fun _ => true, y))) v
  rw [hd0, hd1, minEdgeAssign_congr_top htop_eq]

/-- Total `pmmajmodSum` splits as a fixed `y`-dependent offset plus `∑ i, blockSum y i (w i)`. -/
theorem pmmajmodSum_eval_eq (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) (_w : Fin D.s → Bool) :
    ∃ c₀ : ℤ,
      (∀ w' : Fin D.s → Bool,
        pmmajmodSum (outVert (f (D.inputEquiv.symm (w', y))))
          (outEdge (f (D.inputEquiv.symm (w', y)))) =
        c₀ + ∑ i : Fin D.s, D.blockSum y i (w' i)) := by
  let allV : Finset (Fin m) := Finset.univ.biUnion D.verts
  let c₀ : ℤ := vertexSetSum (outEdge (f (D.inputEquiv.symm (fun _ => false, y))))
    (outVert (f (D.inputEquiv.symm (fun _ => false, y)))) allVᶜ
  refine ⟨c₀, fun w' => ?_⟩
  have hsplit : pmmajmodSum (outVert (f (D.inputEquiv.symm (w', y))))
        (outEdge (f (D.inputEquiv.symm (w', y)))) =
      vertexSetSum (outEdge (f (D.inputEquiv.symm (w', y))))
        (outVert (f (D.inputEquiv.symm (w', y)))) allVᶜ +
      vertexSetSum (outEdge (f (D.inputEquiv.symm (w', y))))
        (outVert (f (D.inputEquiv.symm (w', y)))) allV := by
    simp only [pmmajmodSum_eq, vertexSetSum_eq]
    rw [add_comm, Finset.sum_add_sum_compl allV]
  rw [hsplit]
  congr 1
  · unfold c₀; simp only [vertexSetSum_eq]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_out : ∀ j : Fin D.s, v ∉ D.verts j := fun j hj =>
      (Finset.mem_compl.mp hv) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have hxv : outVert (f (D.inputEquiv.symm (w', y))) v =
        outVert (f (D.inputEquiv.symm (fun _ => false, y))) v :=
      D.eval_wire_eq_of_no_wDep y (treeVertexWire m extra v)
        (fun l => (D.no_dep_outside l v hv_out).2) w' (fun _ => false)
    rw [hxv]
    -- Also treePathParity at v is independent of w' because every ancestor of v is outside allV!
    have hpar : treePathParity (outEdge (f (D.inputEquiv.symm (w', y)))) v =
        treePathParity (outEdge (f (D.inputEquiv.symm (fun _ => false, y)))) v := by
      by_cases hvK : v.1 < D.K
      · refine treePathParity_top_congr (fun j hj =>
          D.eval_wire_eq_of_no_wDep y (treeEdgeWire m extra j)
            (fun l => (D.no_dep_top l j hj).1) w' (fun _ => false)) v hvK
      · have hge : D.K ≤ v.1 := Nat.le_of_not_lt hvK
        have hfrF := Finset.mem_Ico.mp (frontierRoot_mem_frontierRoots (m := m) (K := D.K) hge)
        have hvr : v ∈ smallTree m D.K (frontierRoot D.K v.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge, rfl⟩
        refine treePathParity_smallTree_congr hfrF.1 (lt_min_iff.mp hfrF.2).2
          (fun j hj => D.eval_wire_eq_of_no_wDep y (treeEdgeWire m extra j)
            (fun l => (D.no_dep_top l j hj).1) w' (fun _ => false)) ?_ hvr
        intro j hj
        have hj_out : ∀ l : Fin D.s, j ∉ D.verts l := by
          intro l hjl
          rcases Finset.mem_biUnion.mp hjl with ⟨r, hr, hjr⟩
          have hr_eq : r = frontierRoot D.K v.1 := by
            have h1 := (Finset.mem_filter.mp hj).2.2
            have h2 := (Finset.mem_filter.mp hjr).2.2
            exact h2.symm.trans h1
          subst hr_eq
          exact hv_out l (Finset.mem_biUnion.mpr ⟨frontierRoot D.K v.1, hr, hvr⟩)
        exact D.eval_wire_eq_of_no_wDep y (treeEdgeWire m extra j)
          (fun l => (D.no_dep_outside l j hj_out).1) w' (fun _ => false)
    rw [hpar]
  · simp only [vertexSetSum_eq]
    rw [Finset.sum_biUnion (fun i _ j _ hij => D.verts_disjoint hij)]
    refine Finset.sum_congr rfl fun i _ => D.vertexSetSum_eval_eq_blockSum y w' i

/-- Total vertex Hamming weight `|x|` splits as a fixed `y`-dependent offset plus
`∑ i, blockVertHW y i (w i)`. -/
theorem vertHW_eval_eq (y : {k : Fin ℓ // k ∉ D.wSet} → Bool) :
    ∃ u₀ : ℤ,
      ∀ w : Fin D.s → Bool,
        (hammingWeight (outVert (f (D.inputEquiv.symm (w, y)))) : ℤ) =
          u₀ + ∑ i : Fin D.s, D.blockVertHW y i (w i) := by
  let allV : Finset (Fin m) := Finset.univ.biUnion D.verts
  let u₀ : ℤ := ∑ v ∈ allVᶜ, ((outVert (f (D.inputEquiv.symm (fun _ => false, y))) v).toNat : ℤ)
  refine ⟨u₀, fun w => ?_⟩
  simp only [hammingWeight_eq]
  push_cast
  rw [← Finset.sum_add_sum_compl allV, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hv_out : ∀ j : Fin D.s, v ∉ D.verts j := fun j hj =>
      (Finset.mem_compl.mp hv) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have hxv : outVert (f (D.inputEquiv.symm (w, y))) v =
        outVert (f (D.inputEquiv.symm (fun _ => false, y))) v :=
      D.eval_wire_eq_of_no_wDep y (treeVertexWire m extra v)
        (fun l => (D.no_dep_outside l v hv_out).2) w (fun _ => false)
    rw [hxv]
  · rw [Finset.sum_biUnion (fun i _ j _ hij => D.verts_disjoint hij)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v hv => ?_
    have hxv : outVert (f (D.inputEquiv.symm (w, y))) v = (D.evalBlock y i (w i) v).2 :=
      congrArg Prod.snd (D.eval_block_eq y i w hv)
    rw [hxv]

/-! ### Claim 8.7 core: conditional error probability for good `y` (arbitrary Bernoulli bias `b`) -/

/-- General conditional error lower bound for good `y` under `iidBernoulliPMF D.s b hb`:
works for ANY bias `|b| ≤ 1/2` and any extra-bit count `extra ∈ {0, 1}` via
`lem_MMP_of_sum_explicit`. Reused both for Section 8 (`b = 0`) and Appendix C (biased noise). -/
theorem prob_cond_wrong_ge_of_good {p N_M N_F mParam : ℕ}
    (hp : Nat.Prime p) (hodd : p % 2 = 1) (h2Vp : 2 * D.Vmax < p)
    (hNF_lt_NM : N_F < N_M) (hmParam : mParam ≤ (N_M - N_F) / 2)
    (b : ℝ) (hb : |b| ≤ 1 / 2)
    (y : {k : Fin ℓ // k ∉ D.wSet} → Bool)
    (hy_nf : D.numYFixed y < N_F)
    (hy_min : ∃ w₀ : Fin D.s → Bool, f (D.inputEquiv.symm (w₀, y)) ∉ D.testTM N_M)
    (extraAdd : (Fin (2 * m + extra + 1) → Bool) → ℤ)
    (hextra_const : ∀ w₁ w₂ : Fin D.s → Bool,
      extraAdd (f (D.inputEquiv.symm (w₁, y))) = extraAdd (f (D.inputEquiv.symm (w₂, y)))) :
    (1 / 2 : ℝ) - (1 / 2) * (2 * |b|) ^ mParam -
        (1 + 2 * (mParam : ℝ) * (2 * D.Vmax : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
          (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) ≤
      ((iidBernoulliPMF D.s b hb).toOuterMeasure
        {w : Fin D.s → Bool |
          let z := f (D.inputEquiv.symm (w, y))
          xor (mmMod p (pmmajmodSum (outVert z) (outEdge z) + extraAdd z))
            (intParity ((hammingWeight (outVert z) : ℤ) + extraAdd z)) ≠
          z (Fin.last (2 * m + extra))}).toReal := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨w₀, hw₀⟩ := hy_min
  -- Active blocks J: blocks that are NOT y-fixed and minimal for w₀
  let minSet : Finset (Fin D.s) :=
    Finset.univ.filter fun i : Fin D.s => D.isBlockMinimal (f (D.inputEquiv.symm (w₀, y))) i
  have hmin_gt : N_M < minSet.card := by
    simp only [testTM, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw₀
    exact hw₀
  let fixSet : Finset (Fin D.s) := Finset.univ.filter fun i : Fin D.s => D.isYFixed y i
  have hfix_lt : fixSet.card < N_F := hy_nf
  let J : Finset (Fin D.s) := minSet \ fixSet
  have hJ_card : N_M - N_F ≤ J.card := by
    have h1 : minSet.card - fixSet.card ≤ (minSet \ fixSet).card := Finset.le_card_sdiff _ _
    dsimp only [J]
    omega
  have hJ_ne : ∀ i ∈ J, D.blockSum y i false ≠ D.blockSum y i true := by
    intro i hi
    have hi_min : D.isBlockMinimal (f (D.inputEquiv.symm (w₀, y))) i :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hi_nf : ¬ D.isYFixed y i := by
      intro hfix
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfix⟩)
    refine D.blockSum_ne_of_not_yFixed_of_min y i hi_nf ⟨w₀ i, ?_⟩
    rw [← D.vertexSetSum_eval_eq_blockSum y w₀ i]
    exact hi_min
  -- Extract fixed target bit b₀ and fixed extraAdd c_ex
  let b₀ : Bool := f (D.inputEquiv.symm (fun _ => false, y)) (Fin.last (2 * m + extra))
  have hb₀_eq : ∀ w : Fin D.s → Bool,
      f (D.inputEquiv.symm (w, y)) (Fin.last (2 * m + extra)) = b₀ := fun w =>
    D.eval_wire_eq_of_no_wDep y (Fin.last (2 * m + extra))
      (fun l => D.no_dep_extra_last l (Fin.last (2 * m + extra)) (by simp)) w (fun _ => false)
  let c_ex : ℤ := extraAdd (f (D.inputEquiv.symm (fun _ => false, y)))
  have hc_ex : ∀ w : Fin D.s → Bool, extraAdd (f (D.inputEquiv.symm (w, y))) = c_ex := fun w =>
    hextra_const w (fun _ => false)
  obtain ⟨c₀, hc₀⟩ := D.pmmajmodSum_eval_eq y (fun _ => false)
  obtain ⟨u₀, hu₀⟩ := D.vertHW_eval_eq y
  -- Condition on w outside J using pi_toOuterMeasure_ge_of_cond
  let targetSet : Set (Fin D.s → Bool) :=
    {w | let z := f (D.inputEquiv.symm (w, y))
         xor (mmMod p (pmmajmodSum (outVert z) (outEdge z) + extraAdd z))
           (intParity ((hammingWeight (outVert z) : ℤ) + extraAdd z)) ≠
         z (Fin.last (2 * m + extra))}
  change _ ≤ ((Cslib.Probability.PMF.pi (fun _ : Fin D.s => bernoulliPMF b hb)).toOuterMeasure
    targetSet).toReal
  refine pi_toOuterMeasure_ge_of_cond (fun _ => bernoulliPMF b hb) (fun i => i ∈ J)
    targetSet _ fun wOut => ?_
  -- Reindex J by eJ : Fin J.card ≃ {i : Fin D.s // i ∈ J} and orient each bit so a_j > 0
  let eJ : Fin J.card ≃ {i : Fin D.s // i ∈ J} := (Fintype.equivFinOfCardEq (by simp)).symm
  let flip (j : Fin J.card) : Bool :=
    decide (D.blockSum y (eJ j).1 true < D.blockSum y (eJ j).1 false)
  let orient (j : Fin J.card) (r : Bool) : Bool := xor r (flip j)
  let bOrient (j : Fin J.card) : ℝ := if flip j then -b else b
  have hbOrient : ∀ j : Fin J.card, |bOrient j| ≤ |b| := fun j => by
    unfold bOrient; split_ifs <;> simp
  have hbOrient' : ∀ j : Fin J.card, |bOrient j| ≤ 1 / 2 := fun j => (hbOrient j).trans hb
  let aCoeff (j : Fin J.card) : ℤ :=
    |D.blockSum y (eJ j).1 true - D.blockSum y (eJ j).1 false|
  have ha_pos : ∀ j : Fin J.card, 0 < aCoeff j := fun j =>
    abs_pos.mpr (sub_ne_zero.mpr (hJ_ne (eJ j).1 (eJ j).2).symm)
  have ha_le : ∀ j : Fin J.card, aCoeff j ≤ (2 * D.Vmax : ℕ) := by
    intro j
    have h0l := vertexSetSum_ge_neg_card (outEdge (f (D.inputEquiv.symm (fun _ => false, y))))
      (outVert (f (D.inputEquiv.symm (fun _ => false, y)))) (D.verts (eJ j).1)
    have h0u := vertexSetSum_le_card (outEdge (f (D.inputEquiv.symm (fun _ => false, y))))
      (outVert (f (D.inputEquiv.symm (fun _ => false, y)))) (D.verts (eJ j).1)
    have h1l := vertexSetSum_ge_neg_card (outEdge (f (D.inputEquiv.symm (fun _ => true, y))))
      (outVert (f (D.inputEquiv.symm (fun _ => true, y)))) (D.verts (eJ j).1)
    have h1u := vertexSetSum_le_card (outEdge (f (D.inputEquiv.symm (fun _ => true, y))))
      (outVert (f (D.inputEquiv.symm (fun _ => true, y)))) (D.verts (eJ j).1)
    have hcard : ((D.verts (eJ j).1).card : ℤ) ≤ (D.Vmax : ℤ) := by
      exact_mod_cast D.card_verts_le (eJ j).1
    have hdiff : |D.blockSum y (eJ j).1 true - D.blockSum y (eJ j).1 false| ≤ 2 * (D.Vmax : ℤ) := by
      rw [abs_le]
      change -(2 * (D.Vmax : ℤ)) ≤ _ ∧ _ ≤ 2 * (D.Vmax : ℤ)
      dsimp only [blockSum] at *; constructor <;> omega
    exact_mod_cast hdiff
  let uCoeff (j : Fin J.card) : ℤ :=
    D.blockVertHW y (eJ j).1 (orient j true) - D.blockVertHW y (eJ j).1 (orient j false)
  let aBase : ℤ :=
    c₀ + c_ex +
      (∑ i : {i : Fin D.s // i ∉ J}, D.blockSum y i.1 (wOut i)) +
      (∑ j : Fin J.card, D.blockSum y (eJ j).1 (orient j false))
  let uBase : ℤ :=
    u₀ + c_ex +
      (∑ i : {i : Fin D.s // i ∉ J}, D.blockVertHW y i.1 (wOut i)) +
      (∑ j : Fin J.card, D.blockVertHW y (eJ j).1 (orient j false))
  -- Apply lem_MMP_of_sum_explicit to (aBase, aCoeff, uBase, uCoeff, bOrient) with target = !b₀
  have hmain := lem_MMP_of_sum_explicit hp hodd aBase aCoeff (2 * D.Vmax) ha_pos ha_le h2Vp
    uBase uCoeff bOrient |b| hbOrient hb (by omega : mParam ≤ J.card / 2) (!b₀)
  -- Relate the oriented-product probability to the original subtype probability
  let πR := Cslib.Probability.PMF.pi (fun j : Fin J.card => bernoulliPMF (bOrient j) (hbOrient' j))
  let combR (r : Fin J.card → Bool) : Fin D.s → Bool :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => Bool)).symm
      (fun i => orient (eJ.symm i) (r (eJ.symm i)), wOut)
  let eqvR : (Fin J.card → Bool) ≃ ({i : Fin D.s // i ∈ J} → Bool) :=
    { toFun := fun r i => orient (eJ.symm i) (r (eJ.symm i))
      invFun := fun xS j => xor (xS (eJ j)) (flip j)
      left_inv := fun r => by funext j; simp [orient]
      right_inv := fun xS => by funext i; simp [orient] }
  have hprob_eq : (πR.toOuterMeasure {r |
        xor (mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)))
          (intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ))) = !b₀}).toReal =
      ((Cslib.Probability.PMF.pi (fun _ : {i : Fin D.s // i ∈ J} =>
          bernoulliPMF b hb)).toOuterMeasure
        {xS | (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => Bool)).symm
          (xS, wOut) ∈ targetSet}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp eqvR]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hS_eq : pmmajmodSum (outVert (f (D.inputEquiv.symm (combR r, y))))
          (outEdge (f (D.inputEquiv.symm (combR r, y)))) +
          extraAdd (f (D.inputEquiv.symm (combR r, y))) =
        aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ) := by
      rw [hc₀ (combR r), hc_ex (combR r), ← Finset.sum_add_sum_compl J]
      have h1 : ∑ i ∈ J, D.blockSum y i (combR r i) =
          ∑ j : Fin J.card, (D.blockSum y (eJ j).1 (orient j false) +
            aCoeff j * ((r j).toNat : ℤ)) := by
        rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbit : combR r (eJ j).1 = orient j (r j) := by
          simp [combR, Equiv.piEquivPiSubtypeProd]
        rw [hbit]
        cases hr : r j
        · simp
        · simp only [Bool.toNat_true, Nat.cast_one, mul_one, aCoeff, orient, flip]
          by_cases hlt : D.blockSum y (eJ j).1 true < D.blockSum y (eJ j).1 false
          · simp only [hlt, decide_true, Bool.xor_true, Bool.not_true, Bool.not_false]
            rw [abs_of_neg (sub_neg.mpr hlt)]; ring
          · simp only [hlt, decide_false, Bool.xor_false]
            rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; ring
      have h2 : ∑ i ∈ Jᶜ, D.blockSum y i (combR r i) =
          ∑ i : {i : Fin D.s // i ∉ J}, D.blockSum y i.1 (wOut i) := by
        rw [← Finset.sum_coe_sort Jᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [combR, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      rw [h1, h2, Finset.sum_add_distrib]; simp only [aBase]; ring
    have hU_eq : (hammingWeight (outVert (f (D.inputEquiv.symm (combR r, y)))) : ℤ) +
          extraAdd (f (D.inputEquiv.symm (combR r, y))) =
        uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ) := by
      rw [hu₀ (combR r), hc_ex (combR r), ← Finset.sum_add_sum_compl J]
      have h1 : ∑ i ∈ J, D.blockVertHW y i (combR r i) =
          ∑ j : Fin J.card, (D.blockVertHW y (eJ j).1 (orient j false) +
            uCoeff j * ((r j).toNat : ℤ)) := by
        rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbit : combR r (eJ j).1 = orient j (r j) := by
          simp [combR, Equiv.piEquivPiSubtypeProd]
        rw [hbit]
        cases hr : r j <;> simp [uCoeff]
      have h2 : ∑ i ∈ Jᶜ, D.blockVertHW y i (combR r i) =
          ∑ i : {i : Fin D.s // i ∉ J}, D.blockVertHW y i.1 (wOut i) := by
        rw [← Finset.sum_coe_sort Jᶜ]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun i => ?_
        simp only [combR, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
          Finset.mem_compl.mp i.2, ↓reduceDIte]
        rfl
      rw [h1, h2, Finset.sum_add_distrib]; simp only [uBase]; ring
    have hiff : (xor (mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)))
          (intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ))) = !b₀) ↔
        combR r ∈ targetSet := by
      simp only [targetSet, Set.mem_ofPred_eq, hS_eq, hU_eq, hb₀_eq]
      cases mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)) <;>
        cases intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ)) <;>
        cases b₀ <;> decide
    have heqv_comb : (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => Bool)).symm
        (eqvR r, wOut) = combR r := rfl
    by_cases h : combR r ∈ targetSet
    · have hl : xor (mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)))
          (intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ))) = !b₀ :=
        hiff.mpr h
      simp only [Set.mem_ofPred_eq, heqv_comb, h, hl, ↓reduceIte, πR,
        Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      convert Fintype.prod_equiv eJ
        (fun j => (bernoulliPMF (bOrient j) (hbOrient' j) (r j)).toReal)
        (fun i => (bernoulliPMF b hb (eqvR r i)).toReal) fun j => ?_
      · simp only [eqvR, Equiv.coe_fn_mk, Equiv.symm_apply_apply, bernoulliPMF_apply_toReal,
          bOrient, orient]
        cases flip j <;> cases r j <;> simp; ring
    · have hl : ¬ (xor (mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)))
          (intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ))) = !b₀) :=
        fun h' => h (hiff.mp h')
      simp only [Set.mem_ofPred_eq, heqv_comb, h, hl, ↓reduceIte]
  suffices hle : (1 / 2 : ℝ) - (1 / 2) * (2 * |b|) ^ mParam -
      (1 + 2 * (mParam : ℝ) * (2 * D.Vmax : ℝ)) / (p : ℝ) -
      Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) *
        (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) ≤
      (πR.toOuterMeasure {r |
        xor (mmMod p (aBase + ∑ j : Fin J.card, aCoeff j * ((r j).toNat : ℤ)))
          (intParity (uBase + ∑ j : Fin J.card, uCoeff j * ((r j).toNat : ℤ))) = !b₀}).toReal by
    exact hle.trans_eq (by convert hprob_eq)
  -- Monotonicity from J.card ≥ N_M - N_F
  have hexp_mono : Real.exp (-((J.card / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) ≤
      Real.exp (-(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hcle : (((N_M - N_F) / 2 - mParam : ℕ) : ℝ) ≤ ((J.card / 2 - mParam : ℕ) : ℝ) := by
      exact_mod_cast (show (N_M - N_F) / 2 - mParam ≤ J.card / 2 - mParam by omega)
    have h1b : 0 ≤ 1 - 4 * |b| ^ 2 := by nlinarith [abs_nonneg b]
    have hfac : 0 ≤ (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcle hfac
    linarith [show -((J.card / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 =
      -(((J.card / 2 - mParam : ℕ) : ℝ) * ((1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2)) by ring,
      show -(((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * (1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2 =
      -((((N_M - N_F) / 2 - mParam : ℕ) : ℝ) * ((1 - 4 * |b| ^ 2) / (p : ℝ) ^ 2)) by ring]
  have hcast : ((2 * D.Vmax : ℕ) : ℝ) = (2 * D.Vmax : ℝ) := by push_cast; ring
  rw [hcast] at hmain
  nlinarith [Real.sqrt_nonneg p]

/-! ### Claim 8.9: Bounds on `T_F` and `T_M` under the target distribution -/

/-- Upper bound `|T_F| ≤ 2^(ℓ - N_F)` (just as in Viola / Section 6). -/
theorem card_testTF_le (N_F : ℕ) (hNF : N_F ≤ D.s) :
    (D.testTF N_F).card ≤ 2 ^ (ℓ - N_F) := by
  let Ybad : Finset ({k : Fin ℓ // k ∉ D.wSet} → Bool) :=
    Finset.univ.filter fun y => N_F ≤ D.numYFixed y
  have hcov : D.testTF N_F ⊆ Ybad.biUnion fun y =>
      Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y)) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨w, y, rfl, hy⟩
    exact Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩,
       Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
  have hcard_y : ∀ y ∈ Ybad,
      (Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y))).card ≤
        2 ^ (D.s - N_F) := by
    intro y hy
    let fixSet : Finset (Fin D.s) := Finset.univ.filter fun i : Fin D.s => D.isYFixed y i
    have hfix : N_F ≤ fixSet.card := (Finset.mem_filter.mp hy).2
    let freeSet : Finset (Fin D.s) := fixSetᶜ
    have hfree_card : freeSet.card ≤ D.s - N_F := by
      have h1 : fixSet.card + freeSet.card = D.s := by simp [freeSet]
      omega
    -- Any two w₁, w₂ agreeing on freeSet give the same f(w, y)!
    let proj (w : Fin D.s → Bool) : (i : {i : Fin D.s // i ∈ freeSet}) → Bool := fun i => w i.1
    let lift (wF : {i : Fin D.s // i ∈ freeSet} → Bool) : Fin D.s → Bool :=
      fun i => if hi : i ∈ freeSet then wF ⟨i, hi⟩ else false
    have hsame : ∀ w : Fin D.s → Bool,
        f (D.inputEquiv.symm (w, y)) = f (D.inputEquiv.symm (lift (proj w), y)) := by
      intro w
      funext o
      by_cases hge : 2 * m ≤ o.1
      · exact D.eval_wire_eq_of_no_wDep y o (fun i => D.no_dep_extra_last i o hge) _ _
      · have hv_lt : (if o.1 < m then o.1 else o.1 - m) < m := by split_ifs <;> omega
        set v : Fin m := ⟨if o.1 < m then o.1 else o.1 - m, hv_lt⟩
        by_cases hmem : ∃ i : Fin D.s, v ∈ D.verts i
        · obtain ⟨i, hvi⟩ := hmem
          have heq1 := D.eval_block_eq y i w hvi
          have heq2 := D.eval_block_eq y i (lift (proj w)) hvi
          have hblk : D.evalBlock y i (w i) v = D.evalBlock y i (lift (proj w) i) v := by
            by_cases hi : i ∈ freeSet
            · simp [lift, proj, hi]
            · have hfix_i : D.isYFixed y i := by
                simp only [freeSet, Finset.mem_compl, not_not, fixSet, Finset.mem_filter,
                  Finset.mem_univ, true_and] at hi
                exact hi
              cases hw1 : w i <;> cases hw2 : lift (proj w) i
              · rfl
              · exact hfix_i v hvi
              · exact (hfix_i v hvi).symm
              · rfl
          by_cases hom : o.1 < m
          · have ho_eq : o = treeEdgeWire m extra v := Fin.ext (by simp [treeEdgeWire_eq, v, hom])
            rw [ho_eq]
            exact (congrArg Prod.fst heq1).trans ((congrArg Prod.fst hblk).trans
              (congrArg Prod.fst heq2).symm)
          · have ho_eq : o = treeVertexWire m extra v :=
              Fin.ext (by simp [treeVertexWire_eq, v, hom]; omega)
            rw [ho_eq]
            exact (congrArg Prod.snd heq1).trans ((congrArg Prod.snd hblk).trans
              (congrArg Prod.snd heq2).symm)
        · push Not at hmem
          by_cases hom : o.1 < m
          · have ho_eq : o = treeEdgeWire m extra v := Fin.ext (by simp [treeEdgeWire_eq, v, hom])
            rw [ho_eq]
            exact D.eval_wire_eq_of_no_wDep y _ (fun l => (D.no_dep_outside l v hmem).1) _ _
          · have ho_eq : o = treeVertexWire m extra v :=
              Fin.ext (by simp [treeVertexWire_eq, v, hom]; omega)
            rw [ho_eq]
            exact D.eval_wire_eq_of_no_wDep y _ (fun l => (D.no_dep_outside l v hmem).2) _ _
    have himg_sub : (Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y))) ⊆
        Finset.univ.image fun wF : {i : Fin D.s // i ∈ freeSet} → Bool =>
          f (D.inputEquiv.symm (lift wF, y)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
      exact Finset.mem_image.mpr ⟨proj w, Finset.mem_univ _, (hsame w).symm⟩
    calc (Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y))).card
        ≤ (Finset.univ.image fun wF : {i : Fin D.s // i ∈ freeSet} → Bool =>
            f (D.inputEquiv.symm (lift wF, y))).card := Finset.card_le_card himg_sub
      _ ≤ Fintype.card ({i : Fin D.s // i ∈ freeSet} → Bool) := Finset.card_image_le
      _ = 2 ^ freeSet.card := by simp
      _ ≤ 2 ^ (D.s - N_F) := Nat.pow_le_pow_right (by norm_num) hfree_card
  have hYcard : Ybad.card ≤ 2 ^ (ℓ - D.s) := by
    have hnot_card : Fintype.card {k : Fin ℓ // k ∉ D.wSet} = ℓ - D.s := by
      have hw_card : D.wSet.card = D.s := by simp [ForestDecomposition.wSet_eq]
      have h1 : Fintype.card {k : Fin ℓ // k ∉ D.wSet} = (D.wSetᶜ : Finset (Fin ℓ)).card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
        simp [Fintype.card_coe]
      rw [h1, Finset.card_compl, Fintype.card_fin, hw_card]
    calc Ybad.card ≤ Fintype.card ({k : Fin ℓ // k ∉ D.wSet} → Bool) := Finset.card_le_univ _
      _ = 2 ^ (ℓ - D.s) := by rw [Fintype.card_fun, Fintype.card_bool, hnot_card]
  have hs_le : D.s ≤ ℓ := by
    have h1 : D.wSet.card ≤ Fintype.card (Fin ℓ) := Finset.card_le_univ _
    simpa [ForestDecomposition.wSet_eq] using h1
  calc (D.testTF N_F).card
      ≤ (Ybad.biUnion fun y =>
          Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ y ∈ Ybad,
          (Finset.univ.image fun w : Fin D.s → Bool => f (D.inputEquiv.symm (w, y))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Ybad, 2 ^ (D.s - N_F) := Finset.sum_le_sum hcard_y
    _ = Ybad.card * 2 ^ (D.s - N_F) := by simp
    _ ≤ 2 ^ (ℓ - D.s) * 2 ^ (D.s - N_F) := Nat.mul_le_mul_right _ hYcard
    _ = 2 ^ ((ℓ - D.s) + (D.s - N_F)) := (pow_add 2 _ _).symm
    _ = 2 ^ (ℓ - N_F) := by congr 1; omega

/-- Claim 8.9 (`T_M` part): Under ANY target distribution `targetDist h` (for `h : {0,1}^{2m+extra}
→ {0,1}`), the probability of having at most `N_M` minimal forests is bounded by Chernoff
`exp(-(D.s * 2^(-2 * D.Vmax)) / 8)` whenever `2 * N_M ≤ D.s * 2^(-2 * D.Vmax)`.
Directly reused in both Section 8 and Appendix C (`BiasedNoise`). -/
theorem prob_targetDist_testTM_le (h : (Fin (2 * m + extra) → Bool) → Bool) (N_M : ℕ)
    (hNM : (N_M : ℝ) ≤ (1 / 2 : ℝ) * ((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹)) :
    ((targetDist h).toOuterMeasure
        (D.testTM N_M : Set (Fin (2 * m + extra + 1) → Bool))).toReal ≤
      Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) := by
  classical
  -- Define allV = ⋃_i D.verts i; split (Fin (2m + extra) → Bool) into:
  --  (1) forest assignments `xF : ∀ i : Fin D.s, {v : Fin m // v ∈ D.verts i} → Bool × Bool`
  --  (2) outside bits `xOut` (which include all edge bits of T_0!)
  let allV : Finset (Fin m) := Finset.univ.biUnion D.verts
  let inForestWire (o : Fin (2 * m + extra)) : Prop :=
    (∃ h1 : o.1 < m, (⟨o.1, h1⟩ : Fin m) ∈ allV) ∨
    (∃ h1 : m ≤ o.1 ∧ o.1 < 2 * m, (⟨o.1 - m, by omega⟩ : Fin m) ∈ allV)
  have hsigma_eq : ∀ (i₁ i₂ : Fin D.s) (_h : i₁ = i₂)
      (v₁ : {v : Fin m // v ∈ D.verts i₁}) (v₂ : {v : Fin m // v ∈ D.verts i₂}) (b : Bool),
      v₁.1 = v₂.1 →
      (⟨i₁, v₁, b⟩ : Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool) = ⟨i₂, v₂, b⟩ := by
    rintro i _ rfl ⟨v, _⟩ ⟨_, _⟩ b rfl; rfl
  -- Equivalence between forest wires and Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool
  -- (false = edge wire, true = vertex wire)
  let toF : {o : Fin (2 * m + extra) // inForestWire o} →
      (Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool) := fun ⟨o, ho⟩ =>
    if hom : o.1 < m then
      let hv : (⟨o.1, hom⟩ : Fin m) ∈ allV := by
        rcases ho with ⟨_, h1⟩ | ⟨⟨h1, _⟩, _⟩
        · exact h1
        · omega
      let i : Fin D.s := (Finset.mem_biUnion.mp hv).choose
      have hi : (⟨o.1, hom⟩ : Fin m) ∈ D.verts i := (Finset.mem_biUnion.mp hv).choose_spec.2
      ⟨i, ⟨⟨o.1, hom⟩, hi⟩, false⟩
    else
      have hlt : o.1 - m < m := by
        rcases ho with ⟨h1, _⟩ | ⟨⟨_, h2⟩, _⟩ <;> omega
      let hv : (⟨o.1 - m, hlt⟩ : Fin m) ∈ allV := by
        rcases ho with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hom
        · exact h2
      let i : Fin D.s := (Finset.mem_biUnion.mp hv).choose
      have hi : (⟨o.1 - m, hlt⟩ : Fin m) ∈ D.verts i := (Finset.mem_biUnion.mp hv).choose_spec.2
      ⟨i, ⟨⟨o.1 - m, hlt⟩, hi⟩, true⟩
  let invF : (Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool) →
      {o : Fin (2 * m + extra) // inForestWire o} := fun ⟨i, ⟨v, hv⟩, isVert⟩ =>
    if isVert then
      have hv_all : v ∈ allV := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
      have hv_lt : v.1 < m := v.2
      ⟨⟨m + v.1, by omega⟩, Or.inr ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by
        have hveq : (⟨m + v.1 - m, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only; omega)
        rw [hveq]; exact hv_all⟩⟩
    else
      have hv_all : v ∈ allV := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
      have hv_lt : v.1 < m := v.2
      ⟨⟨v.1, by omega⟩, Or.inl ⟨hv_lt, hv_all⟩⟩
  let eWires : {o : Fin (2 * m + extra) // inForestWire o} ≃
      (Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool) :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨o, ho⟩ => by
        by_cases hom : o.1 < m
        · have hv : (⟨o.1, hom⟩ : Fin m) ∈ allV := by
            rcases ho with ⟨_, h1⟩ | ⟨⟨h1, _⟩, _⟩
            · exact h1
            · omega
          have hto : toF ⟨o, ho⟩ =
              ⟨(Finset.mem_biUnion.mp hv).choose,
                ⟨⟨o.1, hom⟩, (Finset.mem_biUnion.mp hv).choose_spec.2⟩, false⟩ := by
            simp only [toF, hom, ↓reduceDIte]
          rw [hto]
          exact Subtype.ext (Fin.ext rfl)
        · have hlt : o.1 - m < m := by
            rcases ho with ⟨h1, _⟩ | ⟨⟨_, h2⟩, _⟩ <;> omega
          have hv : (⟨o.1 - m, hlt⟩ : Fin m) ∈ allV := by
            rcases ho with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hom
            · exact h2
          have hto : toF ⟨o, ho⟩ =
              ⟨(Finset.mem_biUnion.mp hv).choose,
                ⟨⟨o.1 - m, hlt⟩, (Finset.mem_biUnion.mp hv).choose_spec.2⟩, true⟩ := by
            simp only [toF, hom, ↓reduceDIte]
          rw [hto]
          exact Subtype.ext (Fin.ext (by simp only [invF, ↓reduceIte]; omega))
      right_inv := fun ⟨i, ⟨v, hv⟩, isVert⟩ => by
        cases isVert
        · simp only [invF, toF, Bool.false_eq_true, ↓reduceIte, v.2, ↓reduceDIte]
          have hv' : v ∈ allV := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
          have hi_eq : (Finset.mem_biUnion.mp hv').choose = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (D.verts_disjoint hne)
              (Finset.mem_biUnion.mp hv').choose_spec.2 hv
          exact hsigma_eq _ _ hi_eq _ _ false rfl
        · simp only [invF, toF, ↓reduceIte, show ¬ m + v.1 < m by omega, ↓reduceDIte]
          have hv_all : v ∈ allV := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
          have hv_lt : v.1 < m := v.2
          have hveq : (⟨m + v.1 - m, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only; omega)
          have hv' : (⟨m + v.1 - m, by omega⟩ : Fin m) ∈ allV := by rw [hveq]; exact hv_all
          have hi_eq : (Finset.mem_biUnion.mp hv').choose = i := by
            by_contra hne
            have h1 : v ∈ D.verts (Finset.mem_biUnion.mp hv').choose := by
              convert (Finset.mem_biUnion.mp hv').choose_spec.2
              exact congrArg Fin.val hveq.symm
            exact Finset.disjoint_left.mp (D.verts_disjoint hne) h1 hv
          exact hsigma_eq _ _ hi_eq _ _ true hveq }
  -- Full equivalence: (Fin (2m+extra) → Bool) ≃ (∀ i, ({v // v ∈ D.verts i} × Bool → Bool)) × Out
  let Blk (i : Fin D.s) := {v : Fin m // v ∈ D.verts i} × Bool → Bool
  let Out := {o : Fin (2 * m + extra) // ¬ inForestWire o} → Bool
  let eCurry : ((Σ i : Fin D.s, {v : Fin m // v ∈ D.verts i} × Bool) → Bool) ≃
      (∀ i : Fin D.s, Blk i) :=
    { toFun := fun g i p => g ⟨i, p⟩
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFull : (Fin (2 * m + extra) → Bool) ≃ (∀ i : Fin D.s, Blk i) × Out :=
    (Equiv.piEquivPiSubtypeProd inForestWire (fun _ => Bool)).trans
      (Equiv.prodCongr
        ((eWires.arrowCongr (Equiv.refl Bool)).trans eCurry)
        (Equiv.refl _))
  -- Rewrite targetDist h probability as average over xOut of product measure over xF
  have havg : ((targetDist h).toOuterMeasure
        (D.testTM N_M : Set (Fin (2 * m + extra + 1) → Bool))).toReal =
      (Fintype.card Out : ℝ)⁻¹ * ∑ xOut : Out,
        ((Cslib.Probability.PMF.pi (fun i : Fin D.s => uniformOfFintype (Blk i))).toOuterMeasure
          {xF | Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈
            D.testTM N_M}).toReal := by
    rw [targetDist_eq, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp eFull.symm,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xOut _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xF _ => ?_
    have hcard_eq : (Fintype.card (Fin (2 * m + extra) → Bool) : ℝ) =
        (Fintype.card Out : ℝ) * ∏ i : Fin D.s, (Fintype.card (Blk i) : ℝ) := by
      have h1 : Fintype.card (Fin (2 * m + extra) → Bool) =
          Fintype.card ((∀ i : Fin D.s, Blk i) × Out) := Fintype.card_congr eFull
      rw [h1, Fintype.card_prod, Fintype.card_pi, mul_comm]
      push_cast; rfl
    by_cases hmem : Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈ D.testTM N_M
    · simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq, hmem, ↓reduceIte,
        uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_eq, mul_inv, Finset.prod_inv_distrib]
    · simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq, hmem, ↓reduceIte, mul_zero]
  rw [havg]
  -- Bound the inner probability for EVERY fixed xOut using Chernoff
  have hinner : ∀ xOut : Out,
      ((Cslib.Probability.PMF.pi (fun i : Fin D.s => uniformOfFintype (Blk i))).toOuterMeasure
        {xF | Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈
          D.testTM N_M}).toReal ≤
        Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) := by
    intro xOut
    -- Extract the fixed top-tree edge bits dTop from xOut
    let dTop : Fin m → Bool := fun v =>
      if hmem : v.1 < D.K then
        have hnot : ¬ inForestWire ⟨v.1, by omega⟩ := by
          rintro (⟨_, hv⟩ | ⟨⟨h1, _⟩, _⟩)
          · rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
            have hge := D.verts_ge_K hvi; dsimp only at hge; omega
          · dsimp only at h1; omega
        xOut ⟨⟨v.1, by omega⟩, hnot⟩
      else false
    -- For each block i, the unique minimizing block assignment blkMin i : Blk i
    let blkMin (i : Fin D.s) : Blk i := fun ⟨v, isVert⟩ =>
      if isVert then true else minEdgeAssign (K := D.K) dTop v.1
    -- For every xF, block i is minimal iff xF i = blkMin i!
    have hmin_iff : ∀ (xF : ∀ i : Fin D.s, Blk i) (i : Fin D.s),
        D.isBlockMinimal (Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut)))) i ↔
          xF i = blkMin i := by
      intro xF i
      let z : Fin (2 * m + extra + 1) → Bool :=
        Fin.snoc (α := fun _ => Bool) (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut)))
      change vertexSetSum (outEdge z) (outVert z) (D.verts i) = -((D.verts i).card : ℤ) ↔ _
      simp only [ForestDecomposition.verts_eq]
      rw [claim_unique_min_forest (D.roots i) (D.roots_subset i)]
      have htop_eq : ∀ j : Fin m, j.1 < D.K → outEdge z j = dTop j := by
        intro j hj
        have hnot : ¬ inForestWire ⟨j.1, by omega⟩ := by
          rintro (⟨_, hv⟩ | ⟨⟨h1, _⟩, _⟩)
          · rcases Finset.mem_biUnion.mp hv with ⟨l, _, hvl⟩
            have hge := D.verts_ge_K hvl; dsimp only at hge; omega
          · dsimp only at h1; omega
        have hsnoc : z (treeEdgeWire m extra j) = eFull.symm (xF, xOut) ⟨j.1, by omega⟩ := by
          simp only [z, treeEdgeWire_eq]
          exact Fin.snoc_castSucc (α := fun _ => Bool) (h (eFull.symm (xF, xOut)))
            (eFull.symm (xF, xOut)) (⟨j.1, by omega⟩ : Fin (2 * m + extra))
        simp [outEdge, hsnoc, dTop, hj, eFull, Equiv.piEquivPiSubtypeProd, hnot]; rfl
      have hval_edge : ∀ (v : Fin m) (hv : v ∈ D.verts i),
          outEdge z v = xF i (⟨v, hv⟩, false) := by
        intro v hv
        have hsnoc : z (treeEdgeWire m extra v) = eFull.symm (xF, xOut) ⟨v.1, by omega⟩ := by
          simp only [z, treeEdgeWire_eq]
          exact Fin.snoc_castSucc (α := fun _ => Bool) (h (eFull.symm (xF, xOut)))
            (eFull.symm (xF, xOut)) (⟨v.1, by omega⟩ : Fin (2 * m + extra))
        have hinf : inForestWire ⟨v.1, by omega⟩ :=
          Or.inl ⟨v.2, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩⟩
        have hew : eWires ⟨⟨v.1, by omega⟩, hinf⟩ = ⟨i, ⟨v, hv⟩, false⟩ := by
          have := eWires.right_inv ⟨i, ⟨v, hv⟩, false⟩
          simpa [eWires, invF] using this
        simp only [outEdge, hsnoc, eFull, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply,
          Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hinf, ↓reduceDIte]
        change eCurry.symm xF (eWires ⟨⟨v.1, by omega⟩, hinf⟩) = _
        rw [hew]; rfl
      have hval_vert : ∀ (v : Fin m) (hv : v ∈ D.verts i),
          outVert z v = xF i (⟨v, hv⟩, true) := by
        intro v hv
        have hsnoc : z (treeVertexWire m extra v) = eFull.symm (xF, xOut) ⟨m + v.1, by omega⟩ := by
          simp only [z, treeVertexWire_eq]
          exact Fin.snoc_castSucc (α := fun _ => Bool) (h (eFull.symm (xF, xOut)))
            (eFull.symm (xF, xOut)) (⟨m + v.1, by omega⟩ : Fin (2 * m + extra))
        have hv_lt : v.1 < m := v.2
        have hinf : inForestWire ⟨m + v.1, by omega⟩ :=
          Or.inr ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by
            have hveq : (⟨m + v.1 - m, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only; omega)
            rw [hveq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩⟩
        have hew : eWires ⟨⟨m + v.1, by omega⟩, hinf⟩ = ⟨i, ⟨v, hv⟩, true⟩ := by
          have := eWires.right_inv ⟨i, ⟨v, hv⟩, true⟩
          simpa [eWires, invF] using this
        simp only [outVert, hsnoc, eFull, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply,
          Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hinf, ↓reduceDIte]
        change eCurry.symm xF (eWires ⟨⟨m + v.1, by omega⟩, hinf⟩) = _
        rw [hew]; rfl
      constructor
      · intro hall
        funext ⟨⟨v, hv⟩, isVert⟩
        obtain ⟨hx, hd⟩ := hall v hv
        cases isVert
        · rw [← hval_edge v hv, hd, minEdgeAssign_congr_top htop_eq]; rfl
        · rw [← hval_vert v hv, hx]; rfl
      · intro heq v hv
        have h1 := congrFun heq (⟨v, hv⟩, true)
        have h0 := congrFun heq (⟨v, hv⟩, false)
        rw [hval_vert v hv, hval_edge v hv, minEdgeAssign_congr_top htop_eq]
        exact ⟨h1, h0⟩
    -- Apply Cslib.Probability.PMF.pi_sum_le_one_sub_mul (multiplicative Chernoff bound)
    let score (i : Fin D.s) (v : Blk i) : ℝ := if v = blkMin i then 1 else 0
    have hscore_b : ∀ i v, 0 ≤ score i v ∧ score i v ≤ 1 := fun i v => by
      unfold score; split_ifs <;> norm_num
    have hmean_i : ∀ i : Fin D.s,
        ((2 : ℝ) ^ (2 * D.Vmax))⁻¹ ≤
          ∑ v : Blk i, ((uniformOfFintype (Blk i)) v).toReal * score i v := by
      intro i
      rw [Finset.sum_eq_single (blkMin i)]
      · simp only [score, ↓reduceIte, mul_one, uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Blk, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
          Fintype.card_coe]
        have hle : (D.verts i).card * 2 ≤ 2 * D.Vmax := by
          have hcard : (D.verts i).card ≤ D.Vmax := D.card_verts_le i
          omega
        have hpow : (2 : ℝ) ^ ((D.verts i).card * 2) ≤ (2 : ℝ) ^ (2 * D.Vmax) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
        push_cast
        exact inv_anti₀ (by positivity) hpow
      · intro v _ hne; simp [score, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    set μ_sum : ℝ := ∑ i : Fin D.s,
      ∑ v : Blk i, ((uniformOfFintype (Blk i)) v).toReal * score i v
    have hμ_ge : (D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹ ≤ μ_sum := by
      calc (D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹
          = ∑ _i : Fin D.s, ((2 : ℝ) ^ (2 * D.Vmax))⁻¹ := by simp
        _ ≤ μ_sum := Finset.sum_le_sum fun i _ => hmean_i i
    have hscore_range : ∀ i v, v ∈ (uniformOfFintype (Blk i)).support →
        score i v ∈ Set.Icc (0 : ℝ) 1 := by
      intro i v _; exact hscore_b i v
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun i : Fin D.s => uniformOfFintype (Blk i)) score hscore_range
      (le_refl μ_sum) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsub : {xF : ∀ i : Fin D.s, Blk i |
        Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈ D.testTM N_M} ⊆
        {xF | ∑ i : Fin D.s, score i (xF i) ≤ (1 - 1 / 2) * μ_sum} := by
      intro xF hxF
      simp only [Set.mem_ofPred_eq, testTM, Finset.mem_filter, Finset.mem_univ, true_and] at hxF ⊢
      have hcnt : ∑ i : Fin D.s, score i (xF i) =
          ((Finset.univ.filter fun i : Fin D.s =>
            D.isBlockMinimal (Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF,
              xOut)))) i).card :
            ℝ) := by
        simp only [score, Finset.sum_boole, hmin_iff]
      rw [hcnt]
      have hxF_R : ((Finset.univ.filter fun i : Fin D.s =>
          D.isBlockMinimal (Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut)))) i).card :
          ℝ) ≤ (N_M : ℝ) := by exact_mod_cast hxF
      nlinarith
    have hmono : ((Cslib.Probability.PMF.pi (fun i : Fin D.s =>
          uniformOfFintype (Blk i))).toOuterMeasure
        {xF | Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈
          D.testTM N_M}).toReal ≤
        ((Cslib.Probability.PMF.pi (fun i : Fin D.s =>
            uniformOfFintype (Blk i))).toOuterMeasure
          {xF | ∑ i : Fin D.s, score i (xF i) ≤ (1 - 1 / 2) * μ_sum}).toReal := by
      exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub)
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * μ_sum / 2)) ≤
        Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hmono.trans (hch.trans hexp_le)
  calc (Fintype.card Out : ℝ)⁻¹ * ∑ xOut : Out,
          ((Cslib.Probability.PMF.pi (fun i : Fin D.s => uniformOfFintype (Blk i))).toOuterMeasure
            {xF | Fin.snoc (eFull.symm (xF, xOut)) (h (eFull.symm (xF, xOut))) ∈
              D.testTM N_M}).toReal
      ≤ (Fintype.card Out : ℝ)⁻¹ * ∑ _xOut : Out,
          Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xOut _ => hinner xOut) (by positivity)
    _ = Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card Out : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hpos]

end ForestDecomposition

/-! ### Explicit non-asymptotic TVD lower bound (even `pmmajmod` and odd `pmmajmodOdd`) -/

/-- Explicit non-asymptotic TVD lower bound for any `d`-local function
`f : {0, 1}^ℓ → {0, 1}^{2m + extra + 1}` against `targetDist h` where `h` is either
`pmmajmod p` (`extra = 0`) or `pmmajmodOdd p` (`extra = 1`). -/
theorem thm_classical_LB_tree_explicit {ℓ m extra d p N_M N_F : ℕ}
    (f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool)
    (h : (Fin (2 * m + extra) → Bool) → Bool)
    (extraAdd : (Fin (2 * m + extra + 1) → Bool) → ℤ)
    (hh : ∀ z : Fin (2 * m + extra) → Bool, ∀ b : Bool,
      h z = xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert (Fin.snoc z b))
            (ForestDecomposition.outEdge (Fin.snoc z b)) + extraAdd (Fin.snoc z b)))
          (intParity ((hammingWeight (ForestDecomposition.outVert (Fin.snoc z b)) : ℤ) +
            extraAdd (Fin.snoc z b))))
    (hextra_wire : ∀ (z₁ z₂ : Fin (2 * m + extra + 1) → Bool),
      (∀ o : Fin (2 * m + extra + 1), 2 * m ≤ o.1 → z₁ o = z₂ o) →
      extraAdd z₁ = extraAdd z₂)
    (hloc : IsLocalFunction d f) (hd : 1 ≤ d) (hdm : 4 * d * (extra + 1) ≤ m)
    (hp : Nat.Prime p) (hodd : p % 2 = 1) (hdp : 96 * d ^ 2 < p)
    (hNF_lt_NM : N_F < N_M) (hNM_le_s : N_M ≤ m / (194 * d ^ 3))
    (hNM_half : (N_M : ℝ) ≤ (1 / 2 : ℝ) *
      (((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹))
    (h1_le_half : 1 ≤ (N_M - N_F) / 2) :
    (1 / 2 : ℝ) - (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) -
        (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ (2 * m + extra) * (2 : ℝ) ^ N_F) -
        Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) ≤
      tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
  classical
  by_cases hℓ : 2 * m ≤ ℓ
  · obtain ⟨D, hs_ge, hVmax⟩ := lem_partition_inputs_tree f hloc hd hdm hℓ
    have h2Vp : 2 * D.Vmax < p := by omega
    have hNF_le_s : N_F ≤ D.s := by omega
    let testTS : Finset (Fin (2 * m + extra + 1) → Bool) :=
      Finset.univ.filter fun z =>
        xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert z)
              (ForestDecomposition.outEdge z) + extraAdd z))
          (intParity ((hammingWeight (ForestDecomposition.outVert z) : ℤ) + extraAdd z)) ≠
        z (Fin.last (2 * m + extra))
    let T : Finset (Fin (2 * m + extra + 1) → Bool) :=
      D.testTM N_M ∪ D.testTF N_F ∪ testTS
    -- Lower bound Pr[f(U) ∈ T]
    have hpass : (1 / 2 : ℝ) - (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
        (((uniformOfFintype (Fin ℓ → Bool)).map f).toOuterMeasure
          (T : Set (Fin (2 * m + extra + 1) → Bool))).toReal := by
      rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        ← Equiv.sum_comp D.inputEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hcard_eq : (Fintype.card (Fin ℓ → Bool) : ℝ) =
          (Fintype.card ({k : Fin ℓ // k ∉ D.wSet} → Bool) : ℝ) *
            (Fintype.card (Fin D.s → Bool) : ℝ) := by
        have h1 : Fintype.card (Fin ℓ → Bool) =
            Fintype.card ((Fin D.s → Bool) × ({k : Fin ℓ // k ∉ D.wSet} → Bool)) :=
          Fintype.card_congr D.inputEquiv
        rw [h1, Fintype.card_prod, mul_comm]; push_cast; rfl
      have havg : (∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool, ∑ w : Fin D.s → Bool,
            if D.inputEquiv.symm (w, y) ∈ f ⁻¹' (T : Set _) then
              ((uniformOfFintype (Fin ℓ → Bool)) (D.inputEquiv.symm (w, y))).toReal else 0) =
          (Fintype.card ({k : Fin ℓ // k ∉ D.wSet} → Bool) : ℝ)⁻¹ *
            ∑ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
              ((iidBernoulliPMF D.s 0 (by norm_num)).toOuterMeasure
                {w | f (D.inputEquiv.symm (w, y)) ∈ T}).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [iidBernoulliPMF_zero, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hm : f (D.inputEquiv.symm (w, y)) ∈ T
        · simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq, hm, ↓reduceIte,
            uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_eq, mul_inv]
        · simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq, hm, ↓reduceIte, mul_zero]
      rw [havg]
      have hper_y : ∀ y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
          (1 / 2 : ℝ) - (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
            Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
          ((iidBernoulliPMF D.s 0 (by norm_num)).toOuterMeasure
            {w | f (D.inputEquiv.symm (w, y)) ∈ T}).toReal := by
        intro y
        by_cases hy_nf : D.numYFixed y < N_F
        · by_cases hy_min : ∃ w₀ : Fin D.s → Bool, f (D.inputEquiv.symm (w₀, y)) ∉ D.testTM N_M
          · have hcond := D.prob_cond_wrong_ge_of_good hp hodd h2Vp hNF_lt_NM h1_le_half
              0 (by norm_num) y hy_nf hy_min extraAdd fun w₁ w₂ =>
                hextra_wire _ _ fun o ho =>
                  D.eval_wire_eq_of_no_wDep y o (fun i => D.no_dep_extra_last i o ho) w₁ w₂
            have hsub : {w : Fin D.s → Bool |
                let z := f (D.inputEquiv.symm (w, y))
                xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert z)
                      (ForestDecomposition.outEdge z) + extraAdd z))
                  (intParity ((hammingWeight (ForestDecomposition.outVert z) : ℤ) + extraAdd z)) ≠
                z (Fin.last (2 * m + extra))} ⊆
                {w | f (D.inputEquiv.symm (w, y)) ∈ T} := by
              intro w hw
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
            have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
              ((iidBernoulliPMF D.s 0 (by norm_num)).toOuterMeasure.mono hsub)
            have hcastV : (2 * D.Vmax : ℝ) = (96 * d ^ 2 : ℝ) := by
              rw [hVmax]; push_cast; ring
            simp only [abs_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), pow_one, sub_zero,
              Nat.cast_one, mul_one, hcastV] at hcond
            exact hcond.trans hmono
          · push Not at hy_min
            have hall : {w : Fin D.s → Bool | f (D.inputEquiv.symm (w, y)) ∈ T} = Set.univ := by
              ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (hy_min w))
            rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
            have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
            have h1 : 0 ≤ (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) := by positivity
            have h2 : 0 ≤ Real.sqrt p *
                Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by positivity
            linarith
        · have hall : {w : Fin D.s → Bool | f (D.inputEquiv.symm (w, y)) ∈ T} = Set.univ := by
            ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, y, rfl, Nat.le_of_not_lt hy_nf⟩))
          rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
          have h1 : 0 ≤ (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) := by positivity
          have h2 : 0 ≤ Real.sqrt p *
              Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by positivity
          linarith
      calc (1 / 2 : ℝ) - (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
              Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)
          = (Fintype.card ({k : Fin ℓ // k ∉ D.wSet} → Bool) : ℝ)⁻¹ *
              ∑ _y : {k : Fin ℓ // k ∉ D.wSet} → Bool,
                ((1 / 2 : ℝ) - (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) -
                  Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hpos : (Fintype.card ({k : Fin ℓ // k ∉ D.wSet} → Bool) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hpos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hper_y y) (by positivity)
    -- Upper bound Pr[targetDist h ∈ T]
    have hfail : ((targetDist h).toOuterMeasure
        (T : Set (Fin (2 * m + extra + 1) → Bool))).toReal ≤
        (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ (2 * m + extra) * (2 : ℝ) ^ N_F) +
        Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) := by
      let S_TM : Set (Fin (2 * m + extra + 1) → Bool) := D.testTM N_M
      let S_TF : Set (Fin (2 * m + extra + 1) → Bool) := D.testTF N_F
      let S_TS : Set (Fin (2 * m + extra + 1) → Bool) := testTS
      have hunion : ((targetDist h).toOuterMeasure
          (T : Set (Fin (2 * m + extra + 1) → Bool))).toReal ≤
          ((targetDist h).toOuterMeasure S_TM).toReal +
          ((targetDist h).toOuterMeasure S_TF).toReal +
          ((targetDist h).toOuterMeasure S_TS).toReal := by
        simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hzm : z ∈ D.testTM N_M <;> by_cases hzf : z ∈ D.testTF N_F <;>
          by_cases hzs : z ∈ testTS <;>
          simp [T, S_TM, S_TF, S_TS, hzm, hzf, hzs]
      -- Pr[testTS] = 0
      have hTS : ((targetDist h).toOuterMeasure S_TS).toReal = 0 := by
        rw [targetDist_eq, PMF.toOuterMeasure_map_apply,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hnot : Fin.snoc z (h z) ∉ testTS := by
          simp only [testTS, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Fin.snoc_last]
          exact (hh z (h z)).symm
        simp [S_TS, hnot]
      -- Pr[testTF] ≤ 2^ℓ / (2^(2m+extra) * 2^N_F)
      have hTF : ((targetDist h).toOuterMeasure S_TF).toReal ≤
          (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ (2 * m + extra) * (2 : ℝ) ^ N_F) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hpt : ∀ z : Fin (2 * m + extra + 1) → Bool,
            ((targetDist h) z).toReal ≤ ((2 : ℝ) ^ (2 * m + extra))⁻¹ := by
          intro z
          rw [targetDist_apply]
          split_ifs
          · simp
          · positivity
        have hsum_eq : (∑ z : Fin (2 * m + extra + 1) → Bool,
              @ite ℝ (z ∈ S_TF) (Classical.propDecidable _) ((targetDist h) z).toReal 0) =
            ∑ z ∈ D.testTF N_F, ((targetDist h) z).toReal := by
          rw [show D.testTF N_F = Finset.univ.filter (fun z => z ∈ D.testTF N_F) by
            ext z; simp, Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ∈ D.testTF N_F <;> simp [S_TF, hz]
        refine le_trans (le_of_eq (by convert hsum_eq)) ?_
        calc ∑ z ∈ D.testTF N_F, ((targetDist h) z).toReal
            ≤ ∑ _z ∈ D.testTF N_F, ((2 : ℝ) ^ (2 * m + extra))⁻¹ :=
              Finset.sum_le_sum fun z _ => hpt z
          _ = ((D.testTF N_F).card : ℝ) * ((2 : ℝ) ^ (2 * m + extra))⁻¹ := by simp
          _ ≤ ((2 ^ (ℓ - N_F) : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * m + extra))⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast D.card_testTF_le N_F hNF_le_s)
                (by positivity)
          _ = (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ (2 * m + extra) * (2 : ℝ) ^ N_F) := by
              have hNF_le_ℓ : N_F ≤ ℓ := by
                have h1 : D.wSet.card ≤ Fintype.card (Fin ℓ) := Finset.card_le_univ _
                simp only [ForestDecomposition.wSet_eq, Finset.card_map, Finset.card_univ,
                  Fintype.card_fin] at h1
                omega
              push_cast
              rw [pow_sub₀ (2 : ℝ) (by norm_num) hNF_le_ℓ]
              field_simp
      -- Pr[testTM] ≤ exp(-(s_min * 2^(-96 d^2)) / 8)
      have hNM_D : (N_M : ℝ) ≤ (1 / 2 : ℝ) * ((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) := by
        have hsR : ((m / (194 * d ^ 3) : ℕ) : ℝ) ≤ (D.s : ℝ) := by exact_mod_cast hs_ge
        have hV : 2 * D.Vmax = 96 * d ^ 2 := by omega
        rw [hV]
        have hmul := mul_le_mul_of_nonneg_right hsR
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (96 * d ^ 2)))
        linarith
      have hTM := D.prob_targetDist_testTM_le h N_M hNM_D
      have hTM_mono : Real.exp (-((D.s : ℝ) * ((2 : ℝ) ^ (2 * D.Vmax))⁻¹) / 8) ≤
          Real.exp (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) := by
        apply Real.exp_le_exp.mpr
        have hsR : ((m / (194 * d ^ 3) : ℕ) : ℝ) ≤ (D.s : ℝ) := by exact_mod_cast hs_ge
        have hV : 2 * D.Vmax = 96 * d ^ 2 := by omega
        rw [hV]
        have hmul := mul_le_mul_of_nonneg_right hsR
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (96 * d ^ 2)))
        linarith
      linarith [hunion, hTS, hTF, hTM, hTM_mono]
    have htvd := abs_toOuterMeasure_sub_le_tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
      (targetDist h) (T : Set (Fin (2 * m + extra + 1) → Bool))
    have hsub := (abs_le.mp htvd).2
    linarith [hpass, hfail, hsub]
  · -- Trivial small-input case: ℓ < 2m, so |range f| ≤ 2^ℓ ≤ 2^(2m+extra-1), hence TVD ≥ 1/2!
    let Rng : Finset (Fin (2 * m + extra + 1) → Bool) := Finset.univ.image f
    have h1 : (((uniformOfFintype (Fin ℓ →
      Bool)).map f).toOuterMeasure (Rng : Set _)).toReal = 1 := by
      rw [PMF.toOuterMeasure_map_apply]
      have hall : f ⁻¹' (Rng : Set _) = Set.univ := by
        ext u; simp [Rng]
      rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    have h2 : ((targetDist h).toOuterMeasure (Rng : Set _)).toReal ≤ 1 / 2 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hpt : ∀ z : Fin (2 * m + extra + 1) → Bool,
          ((targetDist h) z).toReal ≤ ((2 : ℝ) ^ (2 * m + extra))⁻¹ := by
        intro z; rw [targetDist_apply]; split_ifs
        · simp
        · positivity
      have hcard : Rng.card ≤ 2 ^ ℓ := by
        calc Rng.card ≤ Fintype.card (Fin ℓ → Bool) := Finset.card_image_le
          _ = 2 ^ ℓ := by simp
      have hpow : (2 : ℝ) ^ ℓ * 2 ≤ (2 : ℝ) ^ (2 * m + extra) := by
        have hnat : 2 ^ (ℓ + 1) ≤ 2 ^ (2 * m + extra) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hR : ((2 ^ (ℓ + 1) : ℕ) : ℝ) ≤ ((2 ^ (2 * m + extra) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR; rw [pow_succ] at hR; linarith
      have hsum_eq : (∑ z : Fin (2 * m + extra + 1) → Bool,
            @ite ℝ (z ∈ (Rng : Set _)) (Classical.propDecidable _) ((targetDist h) z).toReal 0) =
          ∑ z ∈ Rng, ((targetDist h) z).toReal := by
        rw [show Rng = Finset.univ.filter (fun z => z ∈ Rng) by ext z; simp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ Rng <;> simp [hz]
      refine le_trans (le_of_eq (by convert hsum_eq)) ?_
      calc ∑ z ∈ Rng, ((targetDist h) z).toReal
          ≤ ∑ _z ∈ Rng, ((2 : ℝ) ^ (2 * m + extra))⁻¹ := Finset.sum_le_sum fun z _ => hpt z
        _ = (Rng.card : ℝ) * ((2 : ℝ) ^ (2 * m + extra))⁻¹ := by simp
        _ ≤ (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (2 * m + extra))⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ (by positivity)]
            linarith
    have htvd := abs_toOuterMeasure_sub_le_tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
      (targetDist h) (Rng : Set _)
    have hsub := (abs_le.mp htvd).2
    have hge_half : (1 / 2 : ℝ) ≤ tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have ha : 0 ≤ (1 + 2 * (96 * d ^ 2 : ℝ)) / (p : ℝ) := by positivity
    have hb : 0 ≤ Real.sqrt p *
        Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by positivity
    have hc : 0 ≤ (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ (2 * m + extra) * (2 : ℝ) ^ N_F) := by positivity
    have hd_e : 0 ≤ Real.exp
        (-(((m / (194 * d ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d ^ 2))⁻¹) / 8) := by positivity
    linarith

end

end Papers.arxiv_2301_00995
