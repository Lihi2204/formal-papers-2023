module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Papers.arxiv_2311_13679.Defs
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Probability.Minimax
import Papers.arxiv_2311_13679.Indistinguishability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: No-signaling channels and decision tree decomposition

Formalizes Section 3 (`sec:switching-lemma`) of `arXiv:2311.13679`:

- Equivalence of Definition `defn:no-signaling` with `T`-reduced lightcone dependence
  (`reducedChannel_eq_of_eq_on_lightcone`) and proof that every nonlocal channel is a
  no-signaling channel (`VarNonlocalChannel.toNoSignalingChannel`).
- **Proposition** (`cond_reduced_channel_eq`, `main.tex:776-780`): `N^T(x | y_J = Y)` depends
  only on `x_{B(J ∪ T)}`.
- **Corollary** (`cor:restrictions-are-fine`, `main.tex:791-801`): conditioning a no-signaling
  channel on `y_i = Y` (and fixing `x_{B(i)} = X` when `B(i) ≠ ⊥`) yields a smaller NSC.
- **Hybrid decision trees** (`hybridEval`, `main.tex:805-813`), **Claim 1**
  (`hybrid_expectation_unwrap`, `clm:expectation-unwrap`), **Claim 2** (`hybrid_tree_comp`,
  `clm:hybrid-tree-comp`), and **Claim 3** (`vertex_decomp`, `clm:vertex-decomp`).
- **Theorem (`thm:tree-decomp`, `main.tex:734-741`)** (`nsc_decision_tree_decomp`) and its
  nonlocal-channel restatement (`nonlocal_decision_tree_decomp`, `main.tex:249-252`):
  `f ∘ N` equals a randomized decision tree `Γ` with every tree in `Supp(Γ)` of depth at most
  `DT_depth(f)`.
- **Footnote degree bound (`main.tex:744-746`)** (`totalDegree_expect_nsc_le`):
  `deg(E[f ∘ N]) ≤ deg(f)`.
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Quantum Convexity
open scoped BigOperators

/-! ### Basic marginal and no-signaling properties -/

/-- Marginalizing `μ` to `V` and then restricting to `U ⊆ V` equals marginalizing `μ` to `U`. -/
theorem marginalPMF_map_subset {N : ℕ} (μ : PMF (Fin N → Bool)) {U V : Finset (Fin N)}
    (hUV : U ⊆ V) :
    (marginalPMF μ V).map (fun (y : V → Bool) (u : U) => y ⟨u.1, hUV u.2⟩) = marginalPMF μ U := by
  rw [marginalPMF_eq_map, marginalPMF_eq_map, PMF.map_comp]
  rfl

/-- The set `B(T) \ {⊥}` of input coordinates in the backwards lightcone of `T`. -/
@[expose] def lightconeImage {n N : ℕ} (B : Fin N → Option (Fin n)) (T : Finset (Fin N)) :
    Finset (Fin n) :=
  T.biUnion fun j => match B j with
    | none => ∅
    | some i => {i}

/-- BiUnion formula for `lightconeImage`. -/
theorem lightconeImage_eq_biUnion {n N : ℕ} (B : Fin N → Option (Fin n)) (T : Finset (Fin N)) :
    lightconeImage B T =
      T.biUnion fun j => match B j with
        | none => ∅
        | some i => {i} := rfl

/-- `T` is contained in `B⁻¹(B(T) ∪ {⊥})`. -/
theorem subset_lightconePreimage_lightconeImage {n N : ℕ} (B : Fin N → Option (Fin n))
    (T : Finset (Fin N)) :
    T ⊆ lightconePreimage B (lightconeImage B T) := by
  intro j hj
  rw [mem_lightconePreimage]
  intro i hBj
  simp only [lightconeImage, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [hBj]⟩

/-- Equivalent formulation of no-signaling (`main.tex:727`): for any `T ⊆ [N]`, `N^T(x)` depends
only on `x` restricted to `B(T) \ {⊥}`. -/
theorem NoSignalingChannel.reducedChannel_eq_of_eq_on_image {n N : ℕ}
    (M : NoSignalingChannel n N) (T : Finset (Fin N)) {x x' : Fin n → Bool}
    (hx : ∀ i ∈ lightconeImage M.backLightcone T, x i = x' i) :
    reducedChannel M.channel T x = reducedChannel M.channel T x' := by
  have hpre := M.no_signaling (lightconeImage M.backLightcone T) x x' hx
  have hsub := subset_lightconePreimage_lightconeImage M.backLightcone T
  rw [reducedChannel_eq_marginal, reducedChannel_eq_marginal] at hpre ⊢
  rw [← marginalPMF_map_subset _ hsub, ← marginalPMF_map_subset _ hsub, hpre]

/-- Every variable-output `n`-party nonlocal channel is a no-signaling channel with backwards
lightcone mapping party `i`'s output bits to `some i` and referee bits to `none`. -/
noncomputable def VarNonlocalChannel.toNoSignalingChannel {n Nout : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) :
    NoSignalingChannel n Nout where
  channel := N.flatChannel e
  backLightcone idx := match e.symm idx with
    | Sum.inl ⟨i, _⟩ => some i
    | Sum.inr _ => none
  no_signaling := by
    intro S x x' hxx'
    let P := lightconePreimage (fun idx => match e.symm idx with
      | Sum.inl ⟨i, _⟩ => some i
      | Sum.inr _ => none) S
    ext y
    have htoReal : (reducedChannel (N.flatChannel e) P x y).toReal =
        (reducedChannel (N.flatChannel e) P x' y).toReal := by
      -- Express marginal probability via `jointEffect`, where parties outside `S` sum to `I`.
      have hmarg (w : Fin n → Bool) :
          (reducedChannel (N.flatChannel e) P w y).toReal =
            ∑ yr ∈ Finset.univ.filter (fun yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool) =>
              ∀ idx : P, (match e.symm idx.1 with
                | Sum.inl ⟨i, j⟩ => yr.1 i j
                | Sum.inr r => yr.2 r) = y idx),
              N.jointProb w yr.1 yr.2 := by
        rw [reducedChannel_eq_marginal, marginalPMF_eq_map, VarNonlocalChannel.flatChannel_eq_map,
          PMF.map_comp, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun yr _ => by split_ifs <;> simp [PMF.apply_ne_top]),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun yr _ => ?_
        simp only [VarNonlocalChannel.jointPMF_apply, Function.comp_apply]
        have hiff : (y = fun idx : P => match e.symm idx.1 with
            | Sum.inl ⟨i, j⟩ => yr.1 i j
            | Sum.inr r => yr.2 r) ↔
            ∀ idx : P, (match e.symm idx.1 with
              | Sum.inl ⟨i, j⟩ => yr.1 i j
              | Sum.inr r => yr.2 r) = y idx := by
          constructor
          · intro h idx; exact (congrFun h idx).symm
          · intro h; funext idx; exact (h idx).symm
        split_ifs with h1 h2 h2
        · exact ENNReal.toReal_ofReal (N.jointProb_nonneg w yr.1 yr.2)
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · exact ENNReal.toReal_zero
      rw [hmarg x, hmarg x']
      apply Complex.ofReal_injective
      push_cast
      simp_rw [VarNonlocalChannel.ofReal_jointProb, ← dotProduct_sum, ← Matrix.sum_mulVec]
      congr 2
      ext p q
      rw [Matrix.sum_apply, Matrix.sum_apply]
      -- The filter predicate factors across party `i ∈ S`, party `i ∉ S` (unconstrained!), and ref.
      let goodParty (i : Fin n) (yi : Fin (k i) → Bool) : Prop :=
        ∀ j : Fin (k i), (h : e (Sum.inl ⟨i, j⟩) ∈ P) → yi j = y ⟨e (Sum.inl ⟨i, j⟩), h⟩
      let goodRef (yr : Fin mRef → Bool) : Prop :=
        ∀ r : Fin mRef, (h : e (Sum.inr r) ∈ P) → yr r = y ⟨e (Sum.inr r), h⟩
      have hfactor : ∀ yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool),
          (∀ idx : P, (match e.symm idx.1 with
            | Sum.inl ⟨i, j⟩ => yr.1 i j
            | Sum.inr r => yr.2 r) = y idx) ↔
          (∀ i : Fin n, goodParty i (yr.1 i)) ∧ goodRef yr.2 := by
        intro yr
        constructor
        · intro h
          refine ⟨fun i j hj => ?_, fun r hr => ?_⟩
          · simpa [Equiv.symm_apply_apply] using h ⟨e (Sum.inl ⟨i, j⟩), hj⟩
          · simpa [Equiv.symm_apply_apply] using h ⟨e (Sum.inr r), hr⟩
        · rintro ⟨hp, hr⟩ ⟨idx, hidx⟩
          cases hsym : e.symm idx with
          | inl ij =>
            obtain ⟨i, j⟩ := ij
            have hidx' : e (Sum.inl ⟨i, j⟩) = idx := ((Equiv.symm_apply_eq e).mp hsym).symm
            subst hidx'
            exact hp i j hidx
          | inr r =>
            have hidx' : e (Sum.inr r) = idx := ((Equiv.symm_apply_eq e).mp hsym).symm
            subst hidx'
            exact hr r hidx
      have hsum_eq (w : Fin n → Bool) :
          ∑ yr ∈ Finset.univ.filter (fun yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool) =>
            ∀ idx : P, (match e.symm idx.1 with
              | Sum.inl ⟨i, j⟩ => yr.1 i j
              | Sum.inr r => yr.2 r) = y idx),
            N.jointEffect w yr.1 yr.2 p q =
          (∏ i : Fin n, ∑ yi ∈ Finset.univ.filter (goodParty i),
            (N.povm i (w i)).effect yi (p.1 i) (q.1 i)) *
          ∑ yRef ∈ Finset.univ.filter goodRef, N.refPovm.effect yRef p.2 q.2 := by
        classical
        have hfilt : Finset.univ.filter (fun yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool) =>
            ∀ idx : P, (match e.symm idx.1 with
              | Sum.inl ⟨i, j⟩ => yr.1 i j
              | Sum.inr r => yr.2 r) = y idx) =
            (Fintype.piFinset fun i => Finset.univ.filter (goodParty i)) ×ˢ
              (Finset.univ.filter goodRef) := by
          ext yr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Fintype.mem_piFinset, hfactor]
        rw [hfilt, Finset.sum_product]
        simp only [VarNonlocalChannel.jointEffect_apply]
        rw [← Finset.sum_mul_sum]
        congr 1
        exact (Fintype.prod_sum fun i yi => (N.povm i (w i)).effect yi (p.1 i) (q.1 i))
          |> fun _ => (Finset.prod_univ_sum (t := fun i => Finset.univ.filter (goodParty i))
            (f := fun i yi => (N.povm i (w i)).effect yi (p.1 i) (q.1 i))).symm
      rw [hsum_eq x, hsum_eq x']
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [hxx' i hi]
      · -- For `i ∉ S`, `goodParty i` is vacuously true, so the sum is over all `yi` = `1`.
        have hall : Finset.univ.filter (goodParty i) = Finset.univ := by
          ext yi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, goodParty]
          intro j hj
          exfalso
          rw [mem_lightconePreimage] at hj
          exact hi (hj i (by simp [Equiv.symm_apply_apply]))
        rw [hall]
        have hsum1 (w : Fin n → Bool) :
            ∑ yi : Fin (k i) → Bool, (N.povm i (w i)).effect yi (p.1 i) (q.1 i) =
              (1 : Matrix (N.ι i) (N.ι i) ℂ) (p.1 i) (q.1 i) := by
          rw [← Matrix.sum_apply, (N.povm i (w i)).sum_effect]
        rw [hsum1 x, hsum1 x']
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal

/-- The underlying Boolean channel of `N.toNoSignalingChannel e` is `N.flatChannel e`. -/
@[simp] theorem VarNonlocalChannel.toNoSignalingChannel_channel {n Nout : ℕ} {k : Fin n → ℕ}
    {mRef : ℕ} (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) :
    (N.toNoSignalingChannel e).channel = N.flatChannel e := by
  rfl

/-- The backwards lightcone of `N.toNoSignalingChannel e`. -/
@[simp] theorem VarNonlocalChannel.toNoSignalingChannel_backLightcone {n Nout : ℕ}
    {k : Fin n → ℕ} {mRef : ℕ} (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) (idx : Fin Nout) :
    (N.toNoSignalingChannel e).backLightcone idx =
      match e.symm idx with
      | Sum.inl ⟨i, _⟩ => some i
      | Sum.inr _ => none := by
  rfl

/-! ### Proposition (`main.tex:776-780`) and Corollary `cor:restrictions-are-fine` -/

/-- **Proposition (`main.tex:776-780`)**: for `T, J ⊆ [N]`, if `x` and `x'` agree on
`B(J ∪ T) \ {⊥}`, then for every `Y ∈ Supp(N^J(x))`, `Y ∈ Supp(N^J(x'))` and
`N^T(x | y_J = Y) = N^T(x' | y_J = Y)`. -/
theorem cond_reduced_channel_eq {n N : ℕ} (M : NoSignalingChannel n N)
    (T J : Finset (Fin N)) {x x' : Fin n → Bool}
    (hx : ∀ i ∈ lightconeImage M.backLightcone (J ∪ T), x i = x' i)
    (Y : J → Bool) (hY : Y ∈ (reducedChannel M.channel J x).support) :
    ∃ hY' : Y ∈ (reducedChannel M.channel J x').support,
      reducedCondChannel M.channel T J x Y hY =
        reducedCondChannel M.channel T J x' Y hY' := by
  have hJT : reducedChannel M.channel (J ∪ T) x = reducedChannel M.channel (J ∪ T) x' :=
    M.reducedChannel_eq_of_eq_on_image (J ∪ T) hx
  have hJ : reducedChannel M.channel J x = reducedChannel M.channel J x' := by
    have hJT' : marginalPMF (M.channel x) (J ∪ T) = marginalPMF (M.channel x') (J ∪ T) := hJT
    rw [reducedChannel_eq_marginal, reducedChannel_eq_marginal,
      ← marginalPMF_map_subset (M.channel x) (V := J ∪ T) Finset.subset_union_left,
      ← marginalPMF_map_subset (M.channel x') (V := J ∪ T) Finset.subset_union_left, hJT']
  have hY' : Y ∈ (reducedChannel M.channel J x').support := hJ ▸ hY
  refine ⟨hY', ?_⟩
  ext w
  -- Express `reducedCondChannel` purely in terms of the `(J ∪ T)`-marginal!
  have hform (u : Fin n → Bool) (hu : Y ∈ (reducedChannel M.channel J u).support) :
      reducedCondChannel M.channel T J u Y hu w =
        (∑ v ∈ Finset.univ.filter (fun v : (J ∪ T : Finset (Fin N)) → Bool =>
            (fun j : J => v ⟨j.1, Finset.mem_union_left T j.2⟩) = Y ∧
            (fun t : T => v ⟨t.1, Finset.mem_union_right J t.2⟩) = w),
          reducedChannel M.channel (J ∪ T) u v) / reducedChannel M.channel J u Y := by
    rw [reducedCondChannel_eq_marginal, marginalPMF_eq_map, PMF.map_apply, tsum_fintype]
    simp only [condChannel_apply]
    have hstep1 : (∑ z : Fin N → Bool,
        if w = (fun t : T => z t.1) then
          if (fun j : J => z j.1) = Y then M.channel u z / reducedChannel M.channel J u Y else 0
        else 0) =
        (∑ z : Fin N → Bool,
          if (fun j : J => z j.1) = Y ∧ (fun t : T => z t.1) = w then M.channel u z else 0) /
          reducedChannel M.channel J u Y := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp_all
    refine (Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl).trans (hstep1.trans ?_)
    congr 1
    simp_rw [reducedChannel_eq_marginal, marginalPMF_eq_map, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_filter]
    have hpush : ∀ a : (J ∪ T : Finset (Fin N)) → Bool,
        (if (fun j : J => a ⟨j.1, Finset.mem_union_left T j.2⟩) = Y ∧
            (fun t : T => a ⟨t.1, Finset.mem_union_right J t.2⟩) = w then
          ∑ z : Fin N → Bool, @ite ENNReal (a = fun j => z j.1) (Classical.propDecidable _)
            (M.channel u z) 0
        else 0) =
        ∑ z : Fin N → Bool,
          if (fun j : J => a ⟨j.1, Finset.mem_union_left T j.2⟩) = Y ∧
              (fun t : T => a ⟨t.1, Finset.mem_union_right J t.2⟩) = w then
            @ite ENNReal (a = fun j => z j.1) (Classical.propDecidable _) (M.channel u z) 0
          else 0 := fun a => by split_ifs <;> simp
    simp_rw [hpush]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    let v₀ : (J ∪ T : Finset (Fin N)) → Bool := fun a => z a.1
    rw [Finset.sum_eq_single v₀]
    · by_cases hc : (fun j : J => z j.1) = Y ∧ (fun t : T => z t.1) = w
      · simp [v₀, hc]
      · simp [v₀, hc]
    · intro v _ hv
      by_cases hcond : (fun j : J => v ⟨j.1, Finset.mem_union_left T j.2⟩) = Y ∧
          (fun t : T => v ⟨t.1, Finset.mem_union_right J t.2⟩) = w
      · simp [v₀, hcond, hv]
      · simp [hcond]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  rw [hform x hY, hform x' hY', hJT, hJ]

/-- Conditioned `n`-to-`N` NSC obtained by conditioning on `y_i = Y` (and fixing `x_k = X` when
`B(i) = some k`, setting all `B(j) = some k` to `none`). Used internally in Claim 3 and
Theorem `thm:tree-decomp`. -/
noncomputable def NoSignalingChannel.conditionAt {n N : ℕ} (M : NoSignalingChannel n N)
    (i : Fin N) (X Y : Bool)
    (hY : ∀ x : Fin n → Bool,
      (match M.backLightcone i with | none => True | some k => x k = X) →
      (fun _ : ({i} : Finset (Fin N)) => Y) ∈ (reducedChannel M.channel {i} x).support) :
    NoSignalingChannel n N where
  channel x :=
    match hBi : M.backLightcone i with
    | none => condChannel M.channel x {i} (fun _ => Y) (hY x (by rw [hBi]; trivial))
    | some k => condChannel M.channel (Function.update x k X) {i} (fun _ => Y)
        (hY (Function.update x k X) (by rw [hBi]; simp))
  backLightcone :=
    match M.backLightcone i with
    | none => M.backLightcone
    | some k => fun j =>
      match M.backLightcone j with
      | none => none
      | some k' => if k' = k then none else some k'
  no_signaling := by
    intro S x x' hxx'
    generalize hBi : M.backLightcone i = opt at hY ⊢
    cases opt with
    | none =>
      let T := lightconePreimage M.backLightcone S
      have hagree : ∀ a ∈ lightconeImage M.backLightcone ({i} ∪ T), x a = x' a := by
        intro a ha
        simp only [lightconeImage, Finset.mem_biUnion, Finset.mem_union,
          Finset.mem_singleton] at ha
        obtain ⟨j, rfl | hjT, haj⟩ := ha
        · simp [hBi] at haj
        · rw [mem_lightconePreimage] at hjT
          cases hBj : M.backLightcone j with
          | none => simp [hBj] at haj
          | some r =>
            simp only [hBj, Finset.mem_singleton] at haj
            subst haj
            exact hxx' a (hjT a hBj)
      dsimp only
      exact (cond_reduced_channel_eq M T {i} hagree (fun _ => Y) (hY x trivial)).2
    | some k =>
      let B' : Fin N → Option (Fin n) := fun j =>
        match M.backLightcone j with
        | none => none
        | some k' => if k' = k then none else some k'
      let T := lightconePreimage B' S
      have hagree : ∀ a ∈ lightconeImage M.backLightcone ({i} ∪ T),
          Function.update x k X a = Function.update x' k X a := by
        intro a ha
        simp only [lightconeImage, Finset.mem_biUnion, Finset.mem_union,
          Finset.mem_singleton] at ha
        obtain ⟨j, rfl | hjT, haj⟩ := ha
        · simp only [hBi, Finset.mem_singleton] at haj
          subst haj; simp
        · rw [mem_lightconePreimage] at hjT
          cases hBj : M.backLightcone j with
          | none => simp [hBj] at haj
          | some r =>
            simp only [hBj, Finset.mem_singleton] at haj
            subst haj
            by_cases hrk : a = k
            · subst hrk; simp
            · have haS : a ∈ S := hjT a (by simp [B', hBj, hrk])
              simp [hrk, hxx' a haS]
      dsimp only
      exact (cond_reduced_channel_eq M T {i} hagree (fun _ => Y)
        (hY (Function.update x k X) (by simp))).2

/-- **Corollary (`cor:restrictions-are-fine`, `main.tex:791-801`, case `B(i) = ⊥`)**:
conditioning an `n`-to-`(N + 1)` NSC on `y_i = Y` (with `Y ∈ Supp(N^{i})`) and dropping output
coordinate `i` produces an `n`-to-`N` NSC. -/
noncomputable def cor_restrictions_are_fine_none {n N : ℕ} (M : NoSignalingChannel n (N + 1))
    (i : Fin (N + 1)) (hBi : M.backLightcone i = none) (Y : Bool)
    (hY : ∀ x, (fun _ : ({i} : Finset (Fin (N + 1))) => Y) ∈
      (reducedChannel M.channel {i} x).support) :
    NoSignalingChannel n N where
  channel x := (condChannel M.channel x {i} (fun _ => Y) (hY x)).map (· ∘ i.succAbove)
  backLightcone j := M.backLightcone (i.succAbove j)
  no_signaling := by
    intro S x x' hxx'
    let M' := M.conditionAt i false Y (fun x _ => by simpa [hBi] using hY x)
    have hM' : M'.backLightcone = M.backLightcone := by
      funext j; simp [M', NoSignalingChannel.conditionAt, hBi]
    let P := lightconePreimage (fun j => M.backLightcone (i.succAbove j)) S
    let Q := lightconePreimage M.backLightcone S
    have hsub : P.image i.succAbove ⊆ Q := by
      intro a ha
      obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp ha
      simpa [P, Q, mem_lightconePreimage] using hjP
    have hns := M'.no_signaling S x x' hxx'
    rw [hM'] at hns
    have hch (u : Fin n → Bool) :
        M'.channel u = condChannel M.channel u {i} (fun _ => Y) (hY u) := by
      simp only [M', NoSignalingChannel.conditionAt]
      split
      · rfl
      · rename_i k hk; rw [hBi] at hk; cases hk
    have heq (u : Fin n → Bool) :
        reducedChannel (fun z => (condChannel M.channel z {i} (fun _ => Y) (hY z)).map
            (· ∘ i.succAbove)) P u =
          (reducedChannel M'.channel Q u).map (fun (v : Q → Bool) (p : P) =>
            v ⟨i.succAbove p.1, hsub (Finset.mem_image_of_mem _ p.2)⟩) := by
      simp only [reducedChannel_eq_marginal, marginalPMF_eq_map, hch u, PMF.map_comp]
      rfl
    rw [heq x, heq x', hns]

/-- **Corollary (`cor:restrictions-are-fine`, `main.tex:791-801`, case `B(i) = k ≠ ⊥`)**:
fixing `x_k = X` and conditioning an `(n + 1)`-to-`(N + 1)` NSC on `y_i = Y` produces an
`n`-to-`N` NSC after dropping input `k` and output `i`. -/
noncomputable def cor_restrictions_are_fine_some {n N : ℕ}
    (M : NoSignalingChannel (n + 1) (N + 1)) (i : Fin (N + 1)) (k : Fin (n + 1))
    (hBi : M.backLightcone i = some k) (X Y : Bool)
    (hY : ∀ x : Fin (n + 1) → Bool, x k = X →
      (fun _ : ({i} : Finset (Fin (N + 1))) => Y) ∈ (reducedChannel M.channel {i} x).support) :
    NoSignalingChannel n N where
  channel x :=
    (condChannel M.channel (Fin.insertNth (α := fun _ => Bool) k X x) {i} (fun _ => Y)
      (hY (Fin.insertNth (α := fun _ => Bool) k X x)
        (Fin.insertNth_apply_same (α := fun _ => Bool) k X x))).map (· ∘ i.succAbove)
  backLightcone j :=
    match M.backLightcone (i.succAbove j) with
    | none => none
    | some r =>
      if hr : r = k then none
      else some (if h : r.1 < k.1 then ⟨r.1, by omega⟩ else ⟨r.1 - 1, by omega⟩)
  no_signaling := by
    intro S x x' hxx'
    let ins (z : Fin n → Bool) : Fin (n + 1) → Bool :=
      Fin.insertNth (α := fun _ => Bool) k X z
    let B' : Fin N → Option (Fin n) := fun j =>
      match M.backLightcone (i.succAbove j) with
      | none => none
      | some r =>
        if hr : r = k then none
        else some (if h : r.1 < k.1 then ⟨r.1, by omega⟩ else ⟨r.1 - 1, by omega⟩)
    let P := lightconePreimage B' S
    let T := P.image i.succAbove
    have hagree : ∀ a ∈ lightconeImage M.backLightcone ({i} ∪ T), ins x a = ins x' a := by
      intro a ha
      simp only [lightconeImage, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_singleton] at ha
      obtain ⟨j, rfl | hjT, haj⟩ := ha
      · simp only [hBi, Finset.mem_singleton] at haj
        subst haj; simp [ins]
      · obtain ⟨j', hj'P, rfl⟩ := Finset.mem_image.mp hjT
        rw [mem_lightconePreimage] at hj'P
        cases hBj : M.backLightcone (i.succAbove j') with
        | none => simp [hBj] at haj
        | some r =>
          simp only [hBj, Finset.mem_singleton] at haj
          subst haj
          by_cases hak : a = k
          · subst hak; simp [ins]
          · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hak
            subst hu
            have hpred : (if h : (k.succAbove u).1 < k.1 then
                (⟨(k.succAbove u).1, by omega⟩ : Fin n)
              else ⟨(k.succAbove u).1 - 1, by omega⟩) = u := by
              by_cases hlt : u.castSucc < k
              · have huv : (k.succAbove u).1 = u.1 := by
                  rw [Fin.succAbove_of_castSucc_lt k u hlt]; rfl
                have hlt' : (k.succAbove u).1 < k.1 := by rw [huv]; exact hlt
                simp only [hlt', ↓reduceDIte]
                exact Fin.ext huv
              · have hge : k ≤ u.castSucc := not_lt.mp hlt
                have huv : (k.succAbove u).1 = u.1 + 1 := by
                  rw [Fin.succAbove_of_le_castSucc k u hge]; rfl
                have hnot : ¬ (k.succAbove u).1 < k.1 := by
                  have : k.1 ≤ u.1 := hge
                  omega
                simp only [hnot, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
            have huS : u ∈ S := hj'P u (by simp only [B', hBj, hak, ↓reduceDIte, hpred])
            simp only [ins, Fin.insertNth_apply_succAbove]
            exact hxx' u huS
    have hprop := (cond_reduced_channel_eq M T {i} hagree (fun _ => Y)
      (hY (ins x) (Fin.insertNth_apply_same (α := fun _ => Bool) k X x))).2
    have heq (u : Fin n → Bool) :
        reducedChannel (fun z => (condChannel M.channel (ins z) {i} (fun _ => Y)
            (hY (ins z) (Fin.insertNth_apply_same (α := fun _ => Bool) k X z))).map
              (· ∘ i.succAbove)) P u =
          (reducedCondChannel M.channel T {i} (ins u) (fun _ => Y)
            (hY (ins u) (Fin.insertNth_apply_same (α := fun _ => Bool) k X u))).map
              (fun (v : T → Bool) (p : P) => v ⟨i.succAbove p.1,
                Finset.mem_image_of_mem _ p.2⟩) := by
      simp only [reducedChannel_eq_marginal, reducedCondChannel_eq_marginal, marginalPMF_eq_map,
        PMF.map_comp]
      rfl
    rw [heq x, heq x', hprop]

/-! ### Hybrid decision trees and Claims 1, 2, 3 (`main.tex:805-908`) -/

/-- Evaluation of a hybrid decision tree `(τ, G)` (`main.tex:805-813`): follow `τ` on `x` to a
leaf `ι`, then return the 1-bit channel distribution `G ι x`. -/
@[expose] noncomputable def hybridEval {n : ℕ} {α : Type*} (τ : DecisionTree (Fin n) α)
    (G : α → (Fin n → Bool) → PMF Bool) (x : Fin n → Bool) : PMF Bool :=
  G (τ.eval x) x

/-- Replace every leaf labeled `ι` in `τ` by the tree `τ'`, keeping all other leaves. -/
@[expose] def substLeaf {n : ℕ} {α β : Type*} [DecidableEq α]
    (τ : DecisionTree (Fin n) α) (ι : α) (τ' : DecisionTree (Fin n) β) :
    DecisionTree (Fin n) (α ⊕ β) :=
  match τ with
  | .leaf a => if a = ι then τ'.map Sum.inr else .leaf (Sum.inl a)
  | .node i t₀ t₁ => .node i (substLeaf t₀ ι τ') (substLeaf t₁ ι τ')

/-- Evaluation of `substLeaf τ ι τ'`. -/
theorem eval_substLeaf {n : ℕ} {α β : Type*} [DecidableEq α]
    (τ : DecisionTree (Fin n) α) (ι : α) (τ' : DecisionTree (Fin n) β) (x : Fin n → Bool) :
    (substLeaf τ ι τ').eval x =
      if τ.eval x = ι then Sum.inr (τ'.eval x) else Sum.inl (τ.eval x) := by
  induction τ with
  | leaf a =>
    simp only [substLeaf, eval_leaf]
    split_ifs with h <;> simp [h]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x i <;> simp [substLeaf, hx, ih₀, ih₁]

/-- Depth bound for `substLeaf`: replacing a leaf by a tree of depth `d'` adds at most `d'` to
the depth. -/
theorem depth_substLeaf_le {n : ℕ} {α β : Type*} [DecidableEq α]
    (τ : DecisionTree (Fin n) α) (ι : α) (τ' : DecisionTree (Fin n) β) :
    (substLeaf τ ι τ').depth ≤ τ.depth + τ'.depth := by
  induction τ with
  | leaf a =>
    simp only [substLeaf, depth_leaf, zero_add]
    split_ifs <;> simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [substLeaf, depth_node]
    omega

/-- **Claim 1 (`clm:expectation-unwrap`, `main.tex:818-822`)**: replacing leaf channel `G ι` with
an expected channel `E_{ω ~ μ}[H ω]` equals the expected hybrid decision tree over `ω ~ μ`. -/
theorem hybrid_expectation_unwrap {n : ℕ} {α Ω : Type*} [DecidableEq α]
    (τ : DecisionTree (Fin n) α) (G : α → (Fin n → Bool) → PMF Bool) (ι : α)
    (μ : PMF Ω) (H : Ω → (Fin n → Bool) → PMF Bool) (x : Fin n → Bool) :
    hybridEval τ (Function.update G ι (fun z => μ.bind fun ω => H ω z)) x =
      μ.bind fun ω => hybridEval τ (Function.update G ι (H ω)) x := by
  by_cases h : τ.eval x = ι
  · simp [hybridEval, h]
  · simp [hybridEval, h, PMF.bind_const]

/-- **Claim 2 (`clm:hybrid-tree-comp`, `main.tex:824-832`)**: substituting a hybrid decision tree
`(τ', H)` at leaf `ι` of `(τ, G)` yields the hybrid decision tree `(τ ∘_ι τ', Sum.elim G H)`. -/
theorem hybrid_tree_comp {n : ℕ} {α β : Type*} [DecidableEq α]
    (τ : DecisionTree (Fin n) α) (G : α → (Fin n → Bool) → PMF Bool) (ι : α)
    (τ' : DecisionTree (Fin n) β) (H : β → (Fin n → Bool) → PMF Bool) (x : Fin n → Bool) :
    hybridEval τ (Function.update G ι (hybridEval τ' H)) x =
      hybridEval (substLeaf τ ι τ') (Sum.elim G H) x := by
  simp only [hybridEval, eval_substLeaf]
  by_cases h : τ.eval x = ι <;> simp [h, hybridEval]

/-- Monotone coupling decomposing any univariate Boolean channel `(p₀, p₁)` (`p_b = Pr[Y = true |
X = b]`) as a convex combination of the 4 deterministic functions `(L, R) : Bool × Bool` with
support size at most `3` (`main.tex:868-882`). -/
private noncomputable def univariateCoupling (p₀ p₁ : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) : PMF (Bool × Bool) :=
  let w : Bool × Bool → ℝ
    | (true, true) => min p₀ p₁
    | (false, false) => 1 - max p₀ p₁
    | (true, false) => max (p₀ - p₁) 0
    | (false, true) => max (p₁ - p₀) 0
  have hw0 : ∀ ab, 0 ≤ w ab := fun ab => by
    rcases ab with ⟨_ | _, _ | _⟩ <;> simp only [w]
    · linarith [max_le hp₀.2 hp₁.2]
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_min hp₀.1 hp₁.1
  have hsum : ∑ ab : Bool × Bool, w ab = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [w]
    rcases le_total p₀ p₁ with h | h
    · rw [min_eq_left h, max_eq_right h, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left h, max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  PMF.ofFintype (fun ab => ENNReal.ofReal (w ab)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ => hw0 ab), hsum, ENNReal.ofReal_one]

private theorem univariateCoupling_support_le_three (p₀ p₁ : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) :
    ∃ s : Finset (Bool × Bool), s.card ≤ 3 ∧
      ∀ ab ∈ (univariateCoupling p₀ p₁ hp₀ hp₁).support, ab ∈ s := by
  rcases le_total p₀ p₁ with h | h
  · have hnot : (true, false) ∉ (univariateCoupling p₀ p₁ hp₀ hp₁).support := by
      simp [univariateCoupling, max_eq_right (by linarith : p₀ - p₁ ≤ 0)]
    refine ⟨Finset.univ.erase (true, false), by decide, fun ab hab => ?_⟩
    exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hab), Finset.mem_univ _⟩
  · have hnot : (false, true) ∉ (univariateCoupling p₀ p₁ hp₀ hp₁).support := by
      simp [univariateCoupling, max_eq_right (by linarith : p₁ - p₀ ≤ 0)]
    refine ⟨Finset.univ.erase (false, true), by decide, fun ab hab => ?_⟩
    exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hab), Finset.mem_univ _⟩

private theorem univariateCoupling_marginals (p₀ p₁ : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) :
    (∀ L : Bool, ∑ R : Bool, ((univariateCoupling p₀ p₁ hp₀ hp₁) (L, R)).toReal =
      if L then p₀ else 1 - p₀) ∧
    (∀ R : Bool, ∑ L : Bool, ((univariateCoupling p₀ p₁ hp₀ hp₁) (L, R)).toReal =
      if R then p₁ else 1 - p₁) := by
  have hw (ab : Bool × Bool) : ((univariateCoupling p₀ p₁ hp₀ hp₁) ab).toReal =
      match ab with
      | (true, true) => min p₀ p₁
      | (false, false) => 1 - max p₀ p₁
      | (true, false) => max (p₀ - p₁) 0
      | (false, true) => max (p₁ - p₀) 0 := by
    simp only [univariateCoupling, PMF.ofFintype_apply]
    rcases ab with ⟨_ | _, _ | _⟩
    · exact ENNReal.toReal_ofReal (by linarith [max_le hp₀.2 hp₁.2])
    · exact ENNReal.toReal_ofReal (le_max_right _ _)
    · exact ENNReal.toReal_ofReal (le_max_right _ _)
    · exact ENNReal.toReal_ofReal (le_min hp₀.1 hp₁.1)
  constructor
  · intro L
    rw [Fintype.sum_bool, hw, hw]
    rcases le_total p₀ p₁ with h | h
    · cases L
      · simp [max_eq_right h, max_eq_left (by linarith : 0 ≤ p₁ - p₀)]
      · simp [min_eq_left h, max_eq_right (by linarith : p₀ - p₁ ≤ 0)]
    · cases L
      · simp [max_eq_left h, max_eq_right (by linarith : p₁ - p₀ ≤ 0)]
      · simp [min_eq_right h, max_eq_left (by linarith : 0 ≤ p₀ - p₁)]
  · intro R
    rw [Fintype.sum_bool, hw, hw]
    rcases le_total p₀ p₁ with h | h
    · cases R
      · simp [max_eq_right h, max_eq_right (by linarith : p₀ - p₁ ≤ 0)]
      · simp [min_eq_left h, max_eq_left (by linarith : 0 ≤ p₁ - p₀)]
    · cases R
      · simp [max_eq_left h, max_eq_left (by linarith : 0 ≤ p₀ - p₁)]
      · simp [min_eq_right h, max_eq_right (by linarith : p₁ - p₀ ≤ 0)]

/-- Law of total probability for evaluating a node of a decision tree on a Boolean channel. -/
private theorem channelComp_node_eq_sum {n N : ℕ} (ch : BoolChannel n N) (i : Fin N)
    (t₀ t₁ : DecisionTree (Fin N) Bool) (x : Fin n → Bool) (z : Bool) :
    channelComp (DecisionTree.node i t₀ t₁).eval ch x z =
      ∑ ω : Bool,
        @dite _ ((fun _ : ({i} : Finset (Fin N)) => ω) ∈ (reducedChannel ch {i} x).support)
          (Classical.propDecidable _)
          (fun hω => reducedChannel ch {i} x (fun _ => ω) *
            channelComp (cond ω t₁ t₀).eval (fun _ => condChannel ch x {i} (fun _ => ω) hω) x z)
          (fun _ => 0) := by
  classical
  rw [channelComp_eq_map, PMF.map_apply, tsum_fintype]
  have hterm (ω : Bool) :
      (@dite _ ((fun _ : ({i} : Finset (Fin N)) => ω) ∈ (reducedChannel ch {i} x).support)
          (Classical.propDecidable _)
          (fun hω => reducedChannel ch {i} x (fun _ => ω) *
            channelComp (cond ω t₁ t₀).eval (fun _ => condChannel ch x {i} (fun _ => ω) hω) x z)
          (fun _ => 0)) =
      ∑ y : Fin N → Bool, if y i = ω ∧ z = (cond ω t₁ t₀).eval y then ch x y else 0 := by
    by_cases hω : (fun _ : ({i} : Finset (Fin N)) => ω) ∈ (reducedChannel ch {i} x).support
    · rw [dite_eq_left hω, channelComp_eq_map, PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [condChannel_apply]
      have hiff : (fun j : ({i} : Finset (Fin N)) => y j.1) = (fun _ => ω) ↔ y i = ω := by
        constructor
        · intro h; exact congrFun h ⟨i, Finset.mem_singleton_self i⟩
        · intro h; funext ⟨j, hj⟩; dsimp only; rw [Finset.mem_singleton.mp hj]; exact h
      have hpos : reducedChannel ch {i} x (fun _ => ω) ≠ 0 := (PMF.mem_support_iff _ _).mp hω
      have hneTop : reducedChannel ch {i} x (fun _ => ω) ≠ ⊤ := PMF.apply_ne_top _ _
      by_cases hyi : y i = ω <;> by_cases hz : z = (cond ω t₁ t₀).eval y
      · rw [ite_eq_left hz, ite_eq_left (hiff.mpr hyi), ite_eq_left ⟨hyi, hz⟩,
          ENNReal.mul_div_cancel hpos hneTop]
      · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), mul_zero]
      · rw [ite_eq_left hz, ite_eq_right (mt hiff.mp hyi), ite_eq_right (fun h => hyi h.1),
          mul_zero]
      · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), mul_zero]
    · rw [dite_eq_right hω]
      have hzero : reducedChannel ch {i} x (fun _ => ω) = 0 := by
        simpa [PMF.mem_support_iff] using hω
      rw [reducedChannel_eq_marginal, marginalPMF_eq_map, PMF.map_apply, tsum_fintype] at hzero
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · have hyeq : (fun _ : ({i} : Finset (Fin N)) => ω) =
        (fun j : ({i} : Finset (Fin N)) => y j.1) := by
          funext ⟨j, hj⟩; dsimp only; rw [Finset.mem_singleton.mp hj]; exact h.1.symm
        have hterm0 := (Finset.sum_eq_zero_iff.mp hzero) y (Finset.mem_univ y)
        simpa [hyeq] using hterm0
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  cases hy : y i <;> simp [hy]

/-- **Claim 3 (`clm:vertex-decomp`, `main.tex:834-844`)**: decomposing the root vertex of a
decision tree `τ` composed with an NSC `(M, B)` into one of three cases:
(i) `B(i) = ⊥`, mixture of at most 2 strictly shallower `τ_ω ∘ N_ω`;
(ii) `B(i) = k ≠ ⊥`, mixture of at most 3 depth-1 hybrid decision trees querying `x_k` with
strictly shallower NSC leaves; or
(iii) base case (`τ` is a leaf), constant deterministic output. -/
theorem vertex_decomp {n N : ℕ} (τ : DecisionTree (Fin N) Bool) (M : NoSignalingChannel n N) :
    (∃ (μ : PMF Bool) (τ' : Bool → DecisionTree (Fin N) Bool)
        (M' : Bool → NoSignalingChannel n N),
      (∃ s : Finset Bool, s.card ≤ 2 ∧ ∀ ω ∈ μ.support, ω ∈ s) ∧
      (∀ ω, (τ' ω).depth + 1 ≤ τ.depth) ∧
      ∀ x, channelComp τ.eval M.channel x =
        μ.bind fun ω => channelComp (τ' ω).eval (M' ω).channel x) ∨
    (∃ (k : Fin n) (μ : PMF (Bool × Bool))
        (τL τR : Bool × Bool → DecisionTree (Fin N) Bool)
        (ML MR : Bool × Bool → NoSignalingChannel n N),
      (∃ s : Finset (Bool × Bool), s.card ≤ 3 ∧ ∀ ω ∈ μ.support, ω ∈ s) ∧
      (∀ ω, (τL ω).depth + 1 ≤ τ.depth ∧ (τR ω).depth + 1 ≤ τ.depth) ∧
      ∀ x, channelComp τ.eval M.channel x =
        μ.bind fun ω =>
          hybridEval (DecisionTree.node k (.leaf false) (.leaf true))
            (fun b => if b then channelComp (τR ω).eval (MR ω).channel
              else channelComp (τL ω).eval (ML ω).channel) x) ∨
    (∃ b : Bool, ∀ x, channelComp τ.eval M.channel x = PMF.pure b) := by
  classical
  cases τ with
  | leaf b =>
    refine Or.inr (Or.inr ⟨b, fun x => ?_⟩)
    change (M.channel x).map (Function.const _ b) = PMF.pure b
    exact PMF.map_const _ _
  | node i t₀ t₁ =>
    cases hBi : M.backLightcone i with
    | none =>
      -- Case i): `B(i) = ⊥`, so `M^{i}(x)` is independent of `x`.
      left
      let x₀ : Fin n → Bool := fun _ => false
      let μ : PMF Bool :=
        (reducedChannel M.channel {i} x₀).map fun v => v ⟨i, Finset.mem_singleton_self i⟩
      have hindep : ∀ x, reducedChannel M.channel {i} x = reducedChannel M.channel {i} x₀ := by
        intro x
        refine M.reducedChannel_eq_of_eq_on_image {i} fun a ha => ?_
        simp [lightconeImage, hBi] at ha
      have hμ_apply (ω : Bool) (x : Fin n → Bool) :
          μ ω = reducedChannel M.channel {i} x (fun _ => ω) := by
        rw [hindep x]
        simp only [μ, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun _ : ({i} : Finset (Fin N)) => ω)]
        · simp
        · intro v _ hv
          have hne : ω ≠ v ⟨i, Finset.mem_singleton_self i⟩ := fun h => hv <| by
            funext ⟨j, hj⟩
            have hjeq : (⟨j, hj⟩ : ({i} : Finset (Fin N))) = ⟨i, Finset.mem_singleton_self i⟩ :=
              Subtype.ext (Finset.mem_singleton.mp hj)
            rw [hjeq, h]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      let τ' : Bool → DecisionTree (Fin N) Bool := fun ω => cond ω t₁ t₀
      let M' : Bool → NoSignalingChannel n N := fun ω =>
        if hω : (fun _ : ({i} : Finset (Fin N)) => ω) ∈ (reducedChannel M.channel {i} x₀).support
        then M.conditionAt i false ω (fun x _ => by rw [hindep x]; exact hω)
        else M
      refine ⟨μ, τ', M', ⟨Finset.univ, by decide, fun _ _ => Finset.mem_univ _⟩, fun ω => by
          cases ω <;> simp [τ', depth_node], fun x => ?_⟩
      ext z
      rw [channelComp_node_eq_sum, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hμ_apply ω x]
      by_cases hω : (fun _ : ({i} : Finset (Fin N)) => ω) ∈ (reducedChannel M.channel {i} x).support
      · have hω₀ : (fun _ : ({i} : Finset (Fin N)) => ω) ∈
            (reducedChannel M.channel {i} x₀).support := by rwa [← hindep x]
        have hM'ch : (M' ω).channel x = condChannel M.channel x {i} (fun _ => ω) hω := by
          simp only [M', dite_eq_left hω₀, NoSignalingChannel.conditionAt]
          split
          · rfl
          · rename_i k hk; rw [hBi] at hk; cases hk
        rw [dite_eq_left hω]
        simp only [channelComp_eq_map, hM'ch, τ']
      · have h0 : reducedChannel M.channel {i} x (fun _ => ω) = 0 := by
          simpa [PMF.mem_support_iff] using hω
        rw [dite_eq_right hω, h0, zero_mul]
    | some k =>
      -- Case ii): `B(i) = k ≠ ⊥`, decompose univariate channel `M^{i}(x_k)` via monotone coupling.
      right; left
      let xFalse : Fin n → Bool := fun _ => false
      let xTrue : Fin n → Bool := fun _ => true
      have hindep : ∀ x : Fin n → Bool,
          reducedChannel M.channel {i} x =
            reducedChannel M.channel {i} (if x k then xTrue else xFalse) := by
        intro x
        refine M.reducedChannel_eq_of_eq_on_image {i} fun a ha => ?_
        simp only [lightconeImage, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
          hBi] at ha
        rw [ha]
        cases x k <;> simp [xTrue, xFalse]
      let p₀ : ℝ := (reducedChannel M.channel {i} xFalse (fun _ => true)).toReal
      let p₁ : ℝ := (reducedChannel M.channel {i} xTrue (fun _ => true)).toReal
      have hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1 := ⟨ENNReal.toReal_nonneg, by
        have := PMF.coe_le_one (reducedChannel M.channel {i} xFalse) (fun _ => true)
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)⟩
      have hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1 := ⟨ENNReal.toReal_nonneg, by
        have := PMF.coe_le_one (reducedChannel M.channel {i} xTrue) (fun _ => true)
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)⟩
      let μ := univariateCoupling p₀ p₁ hp₀ hp₁
      have hmarg := univariateCoupling_marginals p₀ p₁ hp₀ hp₁
      have hprob_eq (b ω : Bool) :
          (reducedChannel M.channel {i} (if b then xTrue else xFalse) (fun _ => ω)).toReal =
            if b then (if ω then p₁ else 1 - p₁) else (if ω then p₀ else 1 - p₀) := by
        have htot (u : Fin n → Bool) :
            (reducedChannel M.channel {i} u (fun _ => false)).toReal +
            (reducedChannel M.channel {i} u (fun _ => true)).toReal = 1 := by
          have hs := sum_pmf_toReal (reducedChannel M.channel {i} u)
          have hcard : ∑ v : ({i} : Finset (Fin N)) → Bool,
              (reducedChannel M.channel {i} u v).toReal =
              (reducedChannel M.channel {i} u (fun _ => false)).toReal +
              (reducedChannel M.channel {i} u (fun _ => true)).toReal := by
            let e : Bool ≃ (({i} : Finset (Fin N)) → Bool) :=
              { toFun := fun c _ => c
                invFun := fun v => v ⟨i, Finset.mem_singleton_self i⟩
                left_inv := fun _ => rfl
                right_inv := fun v => funext fun ⟨j, hj⟩ => by
                  have hjeq : (⟨j, hj⟩ : ({i} : Finset (Fin N))) =
                      ⟨i, Finset.mem_singleton_self i⟩ :=
                    Subtype.ext (Finset.mem_singleton.mp hj)
                  rw [hjeq] }
            rw [← e.sum_comp, Fintype.sum_bool, add_comm]
            rfl
          linarith
        cases b <;> cases ω <;> simp only [Bool.false_eq_true, ↓reduceIte, p₀, p₁]
        · linarith [htot xFalse]
        · linarith [htot xTrue]
      let τL : Bool × Bool → DecisionTree (Fin N) Bool := fun ω => cond ω.1 t₁ t₀
      let τR : Bool × Bool → DecisionTree (Fin N) Bool := fun ω => cond ω.2 t₁ t₀
      let ML : Bool × Bool → NoSignalingChannel n N := fun ω =>
        if hω : (fun _ : ({i} : Finset (Fin N)) => ω.1) ∈
            (reducedChannel M.channel {i} xFalse).support
        then M.conditionAt i false ω.1 (fun x hx => by
          simp only [hBi] at hx
          rw [hindep x, hx]; simpa using hω)
        else M
      let MR : Bool × Bool → NoSignalingChannel n N := fun ω =>
        if hω : (fun _ : ({i} : Finset (Fin N)) => ω.2) ∈
            (reducedChannel M.channel {i} xTrue).support
        then M.conditionAt i true ω.2 (fun x hx => by
          simp only [hBi] at hx
          rw [hindep x, hx]; simpa using hω)
        else M
      refine ⟨k, μ, τL, τR, ML, MR, univariateCoupling_support_le_three p₀ p₁ hp₀ hp₁,
        fun ⟨b₁, b₂⟩ => ⟨by cases b₁ <;> simp [τL, depth_node],
          by cases b₂ <;> simp [τR, depth_node]⟩, fun x => ?_⟩
      ext z
      rw [channelComp_node_eq_sum, PMF.bind_apply, tsum_fintype]
      cases hxk : x k
      · -- Branch `x k = false`: expand over `L = ω.1`, summing out `R = ω.2`.
        have hupd : Function.update x k false = x := by rw [← hxk, Function.update_eq_self]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun L _ => ?_
        have hbranch : ∀ R : Bool,
            hybridEval (DecisionTree.node k (.leaf false) (.leaf true))
              (fun b => if b then channelComp (τR (L, R)).eval (MR (L, R)).channel
                else channelComp (τL (L, R)).eval (ML (L, R)).channel) x z =
            channelComp (cond L t₁ t₀).eval (ML (L, R)).channel x z := fun R => by
          simp [hybridEval, hxk, τL]
        simp_rw [hbranch]
        have hML_indep : ∀ R : Bool, ML (L, R) = ML (L, false) := fun _ => rfl
        simp_rw [hML_indep, ← Finset.sum_mul]
        have hsum_L : ∑ R : Bool, μ (L, R) = reducedChannel M.channel {i} x (fun _ => L) := by
          apply (ENNReal.toReal_eq_toReal_iff'
            (ENNReal.sum_ne_top.mpr fun R _ => PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          rw [ENNReal.toReal_sum (fun R _ => PMF.apply_ne_top _ _), hmarg.1 L, hindep x, hxk,
            hprob_eq false L]
          simp
        rw [hsum_L]
        by_cases hL : (fun _ : ({i} : Finset (Fin N)) => L) ∈
            (reducedChannel M.channel {i} x).support
        · have hL₀ : (fun _ : ({i} : Finset (Fin N)) => L) ∈
              (reducedChannel M.channel {i} xFalse).support := by
            rwa [hindep x, hxk] at hL
          have hMLch : (ML (L, false)).channel x =
              condChannel M.channel x {i} (fun _ => L) hL := by
            simp only [ML, dite_eq_left hL₀, NoSignalingChannel.conditionAt]
            split
            · rename_i hn; exact False.elim (Option.some_ne_none _ (hBi.symm.trans hn))
            · rename_i k' hk'
              have hkk : k' = k := Option.some.inj (hk'.symm.trans hBi)
              subst hkk
              simp only [hupd]
          rw [dite_eq_left hL]
          simp only [channelComp_eq_map, hMLch]
        · have h0 : reducedChannel M.channel {i} x (fun _ => L) = 0 := by
            simpa [PMF.mem_support_iff] using hL
          rw [dite_eq_right hL, h0, zero_mul]
      · -- Branch `x k = true`: expand over `R = ω.2`, summing out `L = ω.1`.
        have hupd : Function.update x k true = x := by rw [← hxk, Function.update_eq_self]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => ?_
        have hbranch : ∀ L : Bool,
            hybridEval (DecisionTree.node k (.leaf false) (.leaf true))
              (fun b => if b then channelComp (τR (L, R)).eval (MR (L, R)).channel
                else channelComp (τL (L, R)).eval (ML (L, R)).channel) x z =
            channelComp (cond R t₁ t₀).eval (MR (L, R)).channel x z := fun L => by
          simp [hybridEval, hxk, τR]
        simp_rw [hbranch]
        have hMR_indep : ∀ L : Bool, MR (L, R) = MR (false, R) := fun _ => rfl
        simp_rw [hMR_indep, ← Finset.sum_mul]
        have hsum_R : ∑ L : Bool, μ (L, R) = reducedChannel M.channel {i} x (fun _ => R) := by
          apply (ENNReal.toReal_eq_toReal_iff'
            (ENNReal.sum_ne_top.mpr fun L _ => PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          rw [ENNReal.toReal_sum (fun L _ => PMF.apply_ne_top _ _), hmarg.2 R, hindep x, hxk,
            hprob_eq true R]
          simp
        rw [hsum_R]
        by_cases hR : (fun _ : ({i} : Finset (Fin N)) => R) ∈
            (reducedChannel M.channel {i} x).support
        · have hR₀ : (fun _ : ({i} : Finset (Fin N)) => R) ∈
              (reducedChannel M.channel {i} xTrue).support := by
            rwa [hindep x, hxk] at hR
          have hMRch : (MR (false, R)).channel x =
              condChannel M.channel x {i} (fun _ => R) hR := by
            simp only [MR, dite_eq_left hR₀, NoSignalingChannel.conditionAt]
            split
            · rename_i hn; exact False.elim (Option.some_ne_none _ (hBi.symm.trans hn))
            · rename_i k' hk'
              have hkk : k' = k := Option.some.inj (hk'.symm.trans hBi)
              subst hkk
              simp only [hupd]
          rw [dite_eq_left hR]
          simp only [channelComp_eq_map, hMRch]
        · have h0 : reducedChannel M.channel {i} x (fun _ => R) = 0 := by
            simpa [PMF.mem_support_iff] using hR
          rw [dite_eq_right hR, h0, zero_mul]

/-! ### Theorem (`thm:tree-decomp`) and Nonlocal-Channel Restatement -/

/-- Helper: inductive decomposition of `τ ∘ M` into a `PMF` over deterministic decision trees of
depth at most `d` whenever `τ.depth ≤ d`. -/
private theorem exists_pmf_tree_decomp {n N : ℕ} :
    ∀ (d : ℕ) (τ : DecisionTree (Fin N) Bool) (M : NoSignalingChannel n N),
      τ.depth ≤ d →
      ∃ Γ : PMF (DecisionTree (Fin n) Bool),
        (∀ t ∈ Γ.support, t.depth ≤ d) ∧
        (Γ.support.Finite) ∧
        ∀ x : Fin n → Bool, channelComp τ.eval M.channel x = Γ.map (fun t => t.eval x) := by
  intro d
  induction d with
  | zero =>
    intro τ M hd
    cases τ with
    | leaf b =>
      refine ⟨PMF.pure (.leaf b), ?_, by rw [PMF.support_pure]; exact Set.finite_singleton _,
        fun x => ?_⟩
      · intro t ht; rw [PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht; simp
      · have hL : channelComp (DecisionTree.leaf (ι := Fin N) b).eval M.channel x = PMF.pure b :=
          PMF.map_const _ _
        rw [hL]
        simp [PMF.map]
    | node _ _ _ => simp at hd
  | succ d ih =>
    intro τ M hd
    rcases vertex_decomp τ M with
      ⟨μ, τ', M', -, hdepth, heq⟩ | ⟨k, μ, τL, τR, ML, MR, -, hdepth, heq⟩ | ⟨b, heq⟩
    · -- Case i): recurse on each `ω : Bool` and bind under `μ`.
      choose Γ' hΓ'd hΓ'fin hΓ'eq using fun ω => ih (τ' ω) (M' ω) (by have := hdepth ω; omega)
      refine ⟨μ.bind Γ', ?_, ?_, fun x => ?_⟩
      · intro t ht
        obtain ⟨ω, -, ht'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
        exact (hΓ'd ω t ht').trans (Nat.le_succ d)
      · rw [PMF.support_bind]
        exact (Set.toFinite μ.support).biUnion fun ω _ => hΓ'fin ω
      · rw [heq x]
        simp only [PMF.map, PMF.bind_bind]
        congr 1; funext ω
        exact hΓ'eq ω x
    · -- Case ii): recurse on both branches for each `ω : Bool × Bool`, combine with root `k`.
      choose ΓL hΓLd hΓLfin hΓLeq using fun ω => ih (τL ω) (ML ω) (by have := (hdepth ω).1; omega)
      choose ΓR hΓRd hΓRfin hΓReq using fun ω => ih (τR ω) (MR ω) (by have := (hdepth ω).2; omega)
      let Γ : PMF (DecisionTree (Fin n) Bool) :=
        μ.bind fun ω => (ΓL ω).bind fun t₀ => (ΓR ω).map fun t₁ => DecisionTree.node k t₀ t₁
      refine ⟨Γ, ?_, ?_, fun x => ?_⟩
      · intro t ht
        obtain ⟨ω, -, ht1⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
        obtain ⟨t₀, ht₀, ht2⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht1
        obtain ⟨t₁, ht₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht2
        simp only [depth_node]
        have h0 := hΓLd ω t₀ ht₀
        have h1 := hΓRd ω t₁ ht₁
        omega
      · simp only [Γ, PMF.support_bind]
        refine (Set.toFinite μ.support).biUnion fun ω _ => ?_
        refine (hΓLfin ω).biUnion fun t₀ _ => ?_
        rw [PMF.support_map]
        exact (hΓRfin ω).image _
      · rw [heq x]
        simp only [Γ, PMF.map, PMF.bind_bind]
        congr 1; funext ω
        cases hxk : x k
        · simp only [hybridEval, eval_node, hxk, Bool.cond_false, eval_leaf, Bool.false_eq_true,
            ↓reduceIte, hΓLeq ω x, PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_const]
        · simp only [hybridEval, eval_node, hxk, Bool.cond_true, eval_leaf, ↓reduceIte,
            hΓReq ω x, PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_const]
    · -- Case iii): constant deterministic output.
      refine ⟨PMF.pure (.leaf b), ?_, by rw [PMF.support_pure]; exact Set.finite_singleton _,
        fun x => ?_⟩
      · intro t ht; rw [PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht; simp
      · rw [heq x]; simp [PMF.map]

/-- Convert a finitely supported `PMF α` into a `Convexity.StdSimplex ℝ α`. -/
private noncomputable def pmfToStdSimplex {α : Type*} (Γ : PMF α) (hfin : Γ.support.Finite) :
    StdSimplex ℝ α := by
  classical
  let s : Finset α := hfin.toFinset
  let w : α →₀ ℝ :=
    { support := s
      toFun := fun t => (Γ t).toReal
      mem_support_toFun := fun t => by
        simp only [s, Set.Finite.mem_toFinset, PMF.mem_support_iff]
        constructor
        · intro h
          exact (ENNReal.toReal_pos h (PMF.apply_ne_top Γ t)).ne'
        · intro h ht
          simp [ht] at h }
  refine ⟨w, fun t => ENNReal.toReal_nonneg, ?_⟩
  change ∑ t ∈ s, (Γ t).toReal = 1
  have htsum : ∑' t, Γ t = 1 := Γ.tsum_coe
  have hsum_eq : ∑ t ∈ s, Γ t = 1 := by
    rw [← htsum, tsum_eq_sum]
    intro t ht
    simp only [s, Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ht
    exact ht
  have hreal := congrArg ENNReal.toReal hsum_eq
  rw [ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top Γ t), ENNReal.toReal_one] at hreal
  exact hreal

/-- **Theorem (`thm:tree-decomp`, `main.tex:734-741`)**: for any Boolean function
`f : {0,1}^N → {0,1}` and any no-signaling channel `M : {0,1}^n → M({0,1}^N)`, there exists a
randomized decision tree `Γ : Cslib.RandomizedDecisionTree (Fin n) Bool` such that:
(i) for every `x`, `f ∘ M(x)` equals the output distribution of `Γ` on `x` (and hence their
expectations match); and
(ii) every decision tree `τ ∈ Supp(Γ)` has `τ.depth ≤ DT_depth(f)`. -/
theorem nsc_decision_tree_decomp {n N : ℕ} (f : BooleanFunction N) (M : NoSignalingChannel n N) :
    ∃ Γ : RandomizedDecisionTree (Fin n) Bool,
      (∀ x b, (channelComp f M.channel x b).toReal =
        Γ.weights.sum fun t w => if t.eval x = b then w else 0) ∧
      (∀ x, pmfSignExpect (channelComp f M.channel x) =
        Γ.weights.sum fun t w => w * signVal (t.eval x)) ∧
      (∀ t ∈ Γ.weights.support, t.depth ≤ DecisionTree.complexity f) := by
  classical
  obtain ⟨τ, hτ_comp, hτ_depth⟩ := exists_computes_depth_eq_complexity f
  obtain ⟨Γp, hΓd, hΓfin, hΓeq⟩ :=
    exists_pmf_tree_decomp (DecisionTree.complexity f) τ M hτ_depth.le
  let Γ : RandomizedDecisionTree (Fin n) Bool := pmfToStdSimplex Γp hΓfin
  have hcomp_eq : ∀ x, channelComp f M.channel x = channelComp τ.eval M.channel x := fun x => by
    have hfeq : f = τ.eval := funext fun y => (hτ_comp y).symm
    rw [hfeq]
  have hdist : ∀ x b, (channelComp f M.channel x b).toReal =
      Γ.weights.sum fun t w => if t.eval x = b then w else 0 := by
    intro x b
    rw [hcomp_eq x, hΓeq x, PMF.map_apply]
    have htsum : (∑' a, @ite ENNReal (b = a.eval x) (Classical.propDecidable _) (Γp a) 0) =
        ∑ t ∈ hΓfin.toFinset, if t.eval x = b then Γp t else 0 := by
      rw [tsum_eq_sum]
      · refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp_all
      · intro t ht
        simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ht
        simp [ht]
    rw [congrArg ENNReal.toReal htsum,
      ENNReal.toReal_sum (fun t _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    simp only [Finsupp.sum, Γ, pmfToStdSimplex]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  refine ⟨Γ, hdist, fun x => ?_, fun t ht => ?_⟩
  · rw [pmfSignExpect_eq_expect, pmfExpect_eq_sum, Fintype.sum_bool]
    rw [hdist x true, hdist x false]
    simp only [Finsupp.sum, signVal_true, signVal_false, mul_neg, mul_one]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases t.eval x <;> simp
  · have ht' : t ∈ Γp.support := by
      simpa [Γ, pmfToStdSimplex] using ht
    exact hΓd t ht'

/-- **Restated Theorem (`main.tex:249-252`)**: for any Boolean function `f : {0,1}^m → {0,1}` and
any `n`-party nonlocal channel `N` (party `i` receiving 1 bit and responding with `k i` bits,
`∑ i, k i = m`), `f ∘ N` equals a randomized decision tree `Γ` of worst-case depth at most
`DT_depth(f)`. -/
theorem nonlocal_decision_tree_decomp {n m : ℕ} {k : Fin n → ℕ}
    (f : BooleanFunction m) (N : VarNonlocalChannel n k 0)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin 0) ≃ Fin m) :
    ∃ Γ : RandomizedDecisionTree (Fin n) Bool,
      (∀ x b, (channelComp f (N.flatChannel e) x b).toReal =
        Γ.weights.sum fun t w => if t.eval x = b then w else 0) ∧
      (∀ x, pmfSignExpect (channelComp f (N.flatChannel e) x) =
        Γ.weights.sum fun t w => w * signVal (t.eval x)) ∧
      Γ.depth ≤ DecisionTree.complexity f := by
  obtain ⟨Γ, hdist, hexp, hsupp⟩ := nsc_decision_tree_decomp f (N.toNoSignalingChannel e)
  exact ⟨Γ, hdist, hexp, RandomizedDecisionTree.depth_le_iff.mpr hsupp⟩

/-! ### Footnote degree bound (`main.tex:744-746`) -/

/-- **Degree non-increase under no-signaling preprocessing (`main.tex:744-746`)**:
for any Boolean function `f : {0,1}^N → {0,1}` and any NSC `M`, the multilinear Fourier degree of
`x ↦ E[signVal(f ∘ M(x))]` is at most `deg(f)`. -/
theorem totalDegree_expect_nsc_le {n N : ℕ} (f : BooleanFunction N) (M : NoSignalingChannel n N) :
    BitString.totalDegree (fun x => pmfSignExpect (channelComp f M.channel x)) ≤
      QueryComplexity.degree f := by
  rw [BitString.totalDegree_le_iff_mem_lowDegree]
  have h1 : (fun x => pmfSignExpect (channelComp f M.channel x)) =
      ∑ S : Finset (Fin N),
        fourierCoeff (fun y => signVal (f y)) S •
          fun x => pmfExpect (M.channel x) (chi ℝ S) := by
    funext x
    rw [channelComp_eq_map, ← pmfExpect_signVal (M.channel x) f]
    simp only [pmfExpect_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_fourierCoeff_mul_chi (fun y => signVal (f y)) y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases hS : fourierCoeff (fun y => signVal (f y)) S = 0
  · simp [hS]
  · have hScard : S.card ≤ QueryComplexity.degree f :=
      QueryComplexity.card_le_degree_of_fourierCoeff_ne_zero hS
    refine Submodule.smul_mem _ _ ?_
    -- `x ↦ E_{y ~ M(x)}[χ_S(y)]` depends only on `x` restricted to `L := lightconeImage B S`,
    -- where `|L| ≤ |S| ≤ deg(f)`, hence lies in `lowDegree ℝ (Fin n) (deg f)`.
    let L := lightconeImage M.backLightcone S
    have hLcard : L.card ≤ S.card := by
      let fB : Fin N → Finset (Fin n) := fun j =>
        match M.backLightcone j with | none => ∅ | some i => {i}
      calc
        L.card ≤ ∑ j ∈ S, (fB j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ => by
            dsimp only [fB]; cases M.backLightcone j <;> simp
        _ = S.card := by simp
    let g : (Fin n → Bool) → ℝ := fun x => pmfExpect (M.channel x) (chi ℝ S)
    have hdep : ∀ x x' : Fin n → Bool, (∀ i ∈ L, x i = x' i) → g x = g x' := by
      intro x x' hx
      have hmarg := M.reducedChannel_eq_of_eq_on_image S hx
      exact (marginalPMF_eq_iff_expect_chi (M.channel x) (M.channel x') S).mp hmarg S
        Finset.Subset.rfl
    have hg_low : g ∈ lowDegree ℝ (Fin n) L.card := by
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
      intro U hU
      have hnotSub : ¬ U ⊆ L := fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hU)
      obtain ⟨j, hjU, hjL⟩ := Finset.not_subset.mp hnotSub
      -- Flip coordinate `j ∉ L`: `g` is invariant while `χ_U` negates.
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x j (!x j)
      have hflip_inv : Function.Involutive flip := fun x => by
        funext a; by_cases ha : a = j <;> simp [flip, ha]
      have hflip_g : ∀ x, g (flip x) = g x := fun x =>
        hdep (flip x) x fun a ha => by
          have haj : a ≠ j := fun h => hjL (h ▸ ha)
          simp [flip, haj]
      have hflip_chi : ∀ x, chi ℝ U (flip x) = -chi ℝ U x := fun x => by
        simp only [flip, chi_update_of_mem hjU]
        have hbase := chi_update_of_mem (R := ℝ) hjU x (x j)
        rw [Function.update_eq_self] at hbase
        rw [hbase]
        cases x j <;> simp
      rw [fourierCoeff, Finset.expect_eq_sum_div_card]
      have hsum : ∑ x : Fin n → Bool, g x * chi ℝ U x = 0 := by
        have hneg : ∑ x : Fin n → Bool, g x * chi ℝ U x =
            -(∑ x : Fin n → Bool, g x * chi ℝ U x) := by
          have hperm : ∑ x : Fin n → Bool, g (flip x) * chi ℝ U (flip x) =
              ∑ x : Fin n → Bool, g x * chi ℝ U x :=
            Equiv.sum_comp (hflip_inv.toPerm flip) fun x => g x * chi ℝ U x
          conv_lhs => rw [← hperm]
          simp only [hflip_g, hflip_chi, mul_neg, Finset.sum_neg_distrib]
        linarith
      rw [hsum, zero_div]
    exact lowDegree_mono (hLcard.trans hScard) hg_low

/-! ### Non-degenerate witness for Section 3 -/

/-- Non-degenerate joint-hypothesis witness for `nsc_decision_tree_decomp`: the `2`-to-`2`
Popescu–Rohrlich-like XOR no-signaling channel (uniform over strings whose parity matches the
input parity, `main.tex:767-770`) is strictly non-deterministic and, composed with `parity 2`,
decomposes into a randomized decision tree of depth at most `2`. -/
theorem section3_nonvacuity_witness :
    ∃ (M : NoSignalingChannel 2 2) (Γ : RandomizedDecisionTree (Fin 2) Bool),
      M.backLightcone = (fun j => some j) ∧
      (∀ x, M.channel x ≠ PMF.pure x) ∧
      (∀ x, pmfSignExpect (channelComp (parity 2) M.channel x) =
        Γ.weights.sum fun t w => w * signVal (t.eval x)) ∧
      Γ.depth ≤ DecisionTree.complexity (parity 2) := by
  let ch : BoolChannel 2 2 := fun x =>
    PMF.ofFintype (fun y => if parity 2 y = parity 2 x then (2 : ENNReal)⁻¹ else 0) <| by
      have hcard : (Finset.univ.filter fun y : Fin 2 → Bool => parity 2 y = parity 2 x).card =
          2 := by
        cases hpx : parity 2 x
        · decide
        · decide
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let M : NoSignalingChannel 2 2 :=
    { channel := ch
      backLightcone := fun j => some j
      no_signaling := by
        intro S x x' hx
        have hpre : lightconePreimage (fun j : Fin 2 => some j) S = S := by
          ext j; simp [mem_lightconePreimage]
        rw [hpre]
        ext y
        simp only [reducedChannel_eq_marginal, marginalPMF_eq_map, PMF.map_apply, tsum_fintype, ch,
          PMF.ofFintype_apply]
        by_cases hS : S = Finset.univ
        · have heq : x = x' := funext fun i => hx i (hS ▸ Finset.mem_univ i)
          rw [heq]
        · -- Every proper subset `S ⊊ Fin 2` has uniform marginal regardless of `x`.
          have hnotfull : ∃ j : Fin 2, j ∉ S := by
            by_contra h
            push Not at h
            exact hS (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨j, hj⟩ := hnotfull
          let flip : (Fin 2 → Bool) → (Fin 2 → Bool) := fun z => Function.update z j (!z j)
          have hflip_inv : Function.Involutive flip := fun z => by
            funext i; by_cases hi : i = j <;> simp [flip, hi]
          have hflip_marg (z : Fin 2 → Bool) :
              (fun s : S => flip z s.1) = fun s : S => z s.1 := by
            funext ⟨s, hs⟩
            have hne : s ≠ j := fun h => hj (h ▸ hs)
            simp [flip, hne]
          have hflip_par (z : Fin 2 → Bool) : parity 2 (flip z) = !parity 2 z := by
            fin_cases j
            · change parity 2 (Function.update z 0 (!z 0)) = !parity 2 z
              simp only [parity, parityOn_eq_sum, Fin.sum_univ_two, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
              cases z 0 <;> cases z 1 <;> rfl
            · change parity 2 (Function.update z 1 (!z 1)) = !parity 2 z
              simp only [parity, parityOn_eq_sum, Fin.sum_univ_two, Function.update_self,
                Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              cases z 0 <;> cases z 1 <;> rfl
          by_cases hpx : parity 2 x = parity 2 x'
          · rw [hpx]
          · have hperm : ∑ z : Fin 2 → Bool,
                @ite ENNReal (y = fun j : S => flip z j.1) (Classical.propDecidable _)
                  (if parity 2 (flip z) = parity 2 x then (2 : ENNReal)⁻¹ else 0) 0 =
                ∑ z : Fin 2 → Bool,
                @ite ENNReal (y = fun j : S => z j.1) (Classical.propDecidable _)
                  (if parity 2 z = parity 2 x then (2 : ENNReal)⁻¹ else 0) 0 :=
              Equiv.sum_comp (hflip_inv.toPerm flip) fun z =>
                @ite ENNReal (y = fun j : S => z j.1) (Classical.propDecidable _)
                  (if parity 2 z = parity 2 x then (2 : ENNReal)⁻¹ else 0) 0
            refine hperm.symm.trans (Finset.sum_congr rfl fun z _ => ?_)
            simp only [hflip_marg, hflip_par]
            cases hx1 : parity 2 x <;> cases hx2 : parity 2 x' <;> cases hz : parity 2 z <;>
              simp_all }
  have hnondet : ∀ x, M.channel x ≠ PMF.pure x := by
    intro x h
    have hval := congrArg (fun p => p x) h
    simp only [M, ch, PMF.ofFintype_apply, ↓reduceIte, PMF.pure_apply_self] at hval
    have h1 := congrArg ENNReal.toReal hval
    norm_num at h1
  obtain ⟨Γ, _, hexp, hsupp⟩ := nsc_decision_tree_decomp (parity 2) M
  exact ⟨M, Γ, rfl, hnondet, hexp, RandomizedDecisionTree.depth_le_iff.mpr hsupp⟩

end Papers.arxiv_2311_13679
