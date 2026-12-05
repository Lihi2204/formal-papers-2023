module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import Papers.arxiv_2309_10800.TorusKleinHomology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Lower Bound Refuting Theorems 1 and 2 (`theorem:rthBetti`, `theorem: mainresult`)

Using the explicit flat 6-regular closed connected triangulated 2-manifold family
`torusOrKlein M x` (`|S₀| = 3M`, `|S₁| = 9M`, `|S₂| = 6M`, `|S₃| = 0`; `β₁ = 2` on the torus
`x = 0` vs. `β₁ = 1` on every Klein bottle `x = marked z`) from `TorusKlein.lean` and
`TorusKleinHomology.lean`, this module exposes the full simplex-intersection input oracle
`tkInputOracle M x : TKSimplexIdx M × TKSimplexIdx M → Bool` matching `Section II.A`
(`main.tex:179-200`, Eqn. `181`).

Every query `(s, t)` depends on at most two strip bits `{tkStripOf s, tkStripOf t}` of `x`.
Applying Ambainis's quantum adversary bound for arbitrary unitary value oracles
(`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value` from
`CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary`) yields:

`(1 - 2 √(ξ (1 - ξ))) √M ≤ 2 √2 · T` (`T = Ω(√|S₁|)`),

for **every** quantum query algorithm estimating `β₁` to multiplicative accuracy `ε' < 1/3` with
failure probability `ξ ≤ 1/2`. This exponentially refutes the claimed `O(polylog(|S₁|))`
multiplicative Betti-number complexity of both Theorem 2 (`theorem: mainresult`,
`main.tex:705-715`) and Theorem 1 (`theorem:rthBetti`, `main.tex:291-300`).
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

section QuantumQueryLowerBound

/-- Combined index type for all `0`-, `1`-, and `2`-simplices of `torusOrKlein M x` (matching the
paper's integer-indexed simplex model, `main.tex:188`). -/
abbrev TKSimplexIdx (M : ℕ) := TKVert M ⊕ TKEdgeIdx M ⊕ TKFaceIdx M

/-- Vertex set of an indexed simplex of `torusOrKlein M x`. -/
def tkSimplexSet {M : ℕ} [NeZero M] (x : Fin M → Bool) : TKSimplexIdx M → Finset (TKVert M)
  | Sum.inl v => {v}
  | Sum.inr (Sum.inl e) => tkEdge x e
  | Sum.inr (Sum.inr f) => tkFace x f

/-- Strip index (`Fin M`) that the vertex set of an indexed simplex can depend on. -/
def tkStripOf {M : ℕ} : TKSimplexIdx M → Fin M
  | Sum.inl v => (ofLex v).1
  | Sum.inr (Sum.inl e) => e.1
  | Sum.inr (Sum.inr f) => f.1

/-- **Full Input-Model Oracle (`Section II.A`, Eqn. `181`, `main.tex:179-200`)**:
given any pair of indexed simplices `(s, t)`, returns `true` iff `s ∩ t ≠ ∅` (which strictly
subsumes querying any entry of the adjacency/incidence matrices `F₀, F₁, F₂, G₁, G₂`). -/
def tkInputOracle (M : ℕ) [NeZero M] (x : Fin M → Bool) :
    TKSimplexIdx M × TKSimplexIdx M → Bool :=
  fun q => decide (¬ Disjoint (tkSimplexSet x q.1) (tkSimplexSet x q.2))

private lemma tkSimplexSet_eq_of_eq_at_strip {M : ℕ} [NeZero M] {x y : Fin M → Bool}
    (s : TKSimplexIdx M) (h : x (tkStripOf s) = y (tkStripOf s)) :
    tkSimplexSet x s = tkSimplexSet y s := by
  rcases s with v | e | f
  · rfl
  · rcases e with ⟨i, j, t⟩
    dsimp only [tkStripOf] at h
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases ht with rfl | rfl | rfl
    · simp [tkSimplexSet, tkEdge_ring]
    · simp [tkSimplexSet, tkEdge_vert, h]
    · simp [tkSimplexSet, tkEdge_diag, h]
  · rcases f with ⟨i, j, b⟩
    dsimp only [tkStripOf] at h
    cases b
    · simp [tkSimplexSet, tkFace_false, h]
    · simp [tkSimplexSet, tkFace_true, h]

/-- **Oracle Locality**: any entry `(s, t)` of `tkInputOracle M x` depends only on the at most two
bits `x (tkStripOf s)` and `x (tkStripOf t)`. -/
theorem tkInputOracle_eq_of_eq_at_strips {M : ℕ} [NeZero M] {x y : Fin M → Bool}
    (q : TKSimplexIdx M × TKSimplexIdx M)
    (h1 : x (tkStripOf q.1) = y (tkStripOf q.1))
    (h2 : x (tkStripOf q.2) = y (tkStripOf q.2)) :
    tkInputOracle M x q = tkInputOracle M y q := by
  simp only [tkInputOracle, tkSimplexSet_eq_of_eq_at_strip q.1 h1,
    tkSimplexSet_eq_of_eq_at_strip q.2 h2]

private lemma tkInputOracle_marked_injective {M : ℕ} (hM : 3 ≤ M) [NeZero M] :
    Function.Injective (fun z : Fin M => tkInputOracle M (Cslib.Quantum.marked z)) := by
  intro z₁ z₂ heq
  by_contra hne
  let q : TKSimplexIdx M × TKSimplexIdx M :=
    (Sum.inr (Sum.inl (z₁, 1, 1)), Sum.inl (tkv (z₁ + 1) 1))
  have hval := congrFun heq q
  dsimp only at hval
  have h1 : tkInputOracle M (Cslib.Quantum.marked z₁) q = false := by
    simp only [tkInputOracle, q, tkSimplexSet, tkEdge_vert, Cslib.Quantum.marked,
      decide_eq_false_iff_not, Classical.not_not, Finset.disjoint_singleton_right,
      Finset.mem_insert, Finset.mem_singleton, not_or, decide_true, stripPerm_true]
    refine ⟨fun h => tk_fin_ne_add_one hM z₁ (tkv_inj h).1.symm, fun h => ?_⟩
    have := (tkv_inj h).2
    revert this; decide
  have h2 : tkInputOracle M (Cslib.Quantum.marked z₂) q = true := by
    have hne' : z₁ ≠ z₂ := hne
    simp only [tkInputOracle, q, tkSimplexSet, tkEdge_vert, Cslib.Quantum.marked, hne',
      decide_eq_true_eq, Finset.disjoint_singleton_right, Classical.not_not,
      Finset.mem_insert, Finset.mem_singleton, decide_false, stripPerm_false]
    exact Or.inr trivial
  rw [h1, h2] at hval
  exact Bool.false_ne_true hval

private lemma tkInputOracle_marked_ne_zero {M : ℕ} (hM : 3 ≤ M) [NeZero M] (z : Fin M) :
    tkInputOracle M (Cslib.Quantum.marked z) ≠ tkInputOracle M (fun _ => false) := by
  intro heq
  let q : TKSimplexIdx M × TKSimplexIdx M :=
    (Sum.inr (Sum.inl (z, 1, 1)), Sum.inl (tkv (z + 1) 1))
  have hval := congrFun heq q
  have h1 : tkInputOracle M (Cslib.Quantum.marked z) q = false := by
    simp only [tkInputOracle, q, tkSimplexSet, tkEdge_vert, Cslib.Quantum.marked,
      decide_eq_false_iff_not, Classical.not_not, Finset.disjoint_singleton_right,
      Finset.mem_insert, Finset.mem_singleton, not_or, decide_true, stripPerm_true]
    refine ⟨fun h => tk_fin_ne_add_one hM z (tkv_inj h).1.symm, fun h => ?_⟩
    have := (tkv_inj h).2
    revert this; decide
  have h2 : tkInputOracle M (fun _ => false) q = true := by
    simp [tkInputOracle, q, tkSimplexSet, tkEdge_vert, stripPerm_false]
  rw [h1, h2] at hval
  exact Bool.false_ne_true hval

/-- **Main Quantum Query Lower Bound (`Ω(√M) = Ω(√|S₁|)`)**:
For every `M ≥ 3`, any `T`-query quantum algorithm (with arbitrary finite value register `V`,
arbitrary finite workspace `W`, and arbitrary unitary oracle family `step : Bool → U(V)`)
querying the paper's full simplex-intersection oracle `tkInputOracle M` that estimates
`TauCeti.bettiNumber ℝ |torusOrKlein M x| 1` to multiplicative accuracy `ε' < 1/3` with failure
probability `ξ ≤ 1/2` on the flat triangulated torus (`x = 0`, `β₁ = 2`) and every flat
triangulated Klein bottle (`x = marked z`, `β₁ = 1`) MUST satisfy:

`(1 - 2 √(ξ (1 - ξ))) √M ≤ 2 √2 · T`. -/
theorem quantum_query_lower_bound_betti_one {M : ℕ} (hM : 3 ≤ M) [NeZero M]
    {V W : Type*} [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W)
    {ψ₀ : Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W}
    (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (TKSimplexIdx M × TKSimplexIdx M) × V × W → ℝ)
    {ε' ξ : ℝ} (hε' : ε' < 1 / 3) (hξ : 2 * ξ ≤ 1)
    (hTorus : 1 - ξ ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (fun _ => false)) T)
      (Finset.univ.filter fun q =>
        |out q - (TauCeti.bettiNumber ℝ
          (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 1 : ℝ)| ≤
        ε' * (TauCeti.bettiNumber ℝ
          (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 1 : ℝ)))
    (hKlein : ∀ z : Fin M, 1 - ξ ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (Cslib.Quantum.marked z)) T)
      (Finset.univ.filter fun q =>
        |out q - (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization
            (torusOrKlein M (Cslib.Quantum.marked z))) 1 : ℝ)| ≤
        ε' * (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization
            (torusOrKlein M (Cslib.Quantum.marked z))) 1 : ℝ))) :
    (1 - 2 * Real.sqrt (ξ * (1 - ξ))) * Real.sqrt M ≤ 2 * (T : ℝ) * Real.sqrt 2 := by
  classical
  let x₀ := tkInputOracle M (fun _ => false)
  let pairOf : Fin M →
      ((TKSimplexIdx M × TKSimplexIdx M → Bool) × (TKSimplexIdx M × TKSimplexIdx M → Bool)) :=
    fun z => (x₀, tkInputOracle M (Cslib.Quantum.marked z))
  have hpair_inj : Function.Injective pairOf := fun z₁ z₂ h =>
    tkInputOracle_marked_injective hM (Prod.mk.inj h).2
  let R := Finset.univ.image pairOf
  have hR_ne : R.Nonempty :=
    ⟨pairOf ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let outBool : (TKSimplexIdx M × TKSimplexIdx M) × V × W → Bool :=
    fun q => decide (|out q - 2| ≤ ε' * 2)
  let target : (TKSimplexIdx M × TKSimplexIdx M → Bool) → Bool :=
    fun oracle => decide (oracle = x₀)
  have hne : ∀ p ∈ R, target p.1 ≠ target p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    simp only [pairOf, target, decide_true, ne_eq, Bool.true_eq, decide_eq_true_eq]
    exact tkInputOracle_marked_ne_zero hM z
  have h1 : ∀ p ∈ R, 1 - ξ ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue step U ψ₀ p.1 T) {q | outBool q = target p.1} := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    have hbt := (bettiNumber_one_torus hM).2
    have hT := hTorus
    rw [hbt] at hT
    convert hT using 2
    ext q
    simp [outBool, target, pairOf]
  have h2 : ∀ p ∈ R, 1 - ξ ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue step U ψ₀ p.2 T) {q | outBool q = target p.2} := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    have hbk := (bettiNumber_one_klein hM z).2
    have hK := hKlein z
    rw [hbk] at hK
    have hsub : (Finset.univ.filter fun q => |out q - (1 : ℕ)| ≤ ε' * (1 : ℕ)) ⊆
        (Finset.univ.filter fun q => outBool q = target (pairOf z).2) := by
      intro q hq
      have hdist : |out q - 1| ≤ ε' := by
        simpa using (Finset.mem_filter.mp hq).2
      have hfar : ¬ (|out q - 2| ≤ ε' * 2) := by
        intro hle
        have hup : out q ≤ 1 + ε' := by linarith [(abs_le.mp hdist).2]
        have hlo : 2 - 2 * ε' ≤ out q := by linarith [(abs_le.mp hle).1]
        linarith
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, outBool, target, pairOf, x₀,
        decide_eq_false hfar, decide_eq_false (tkInputOracle_marked_ne_zero hM z)]
    have hmono : Cslib.Quantum.measureProb
        (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (Cslib.Quantum.marked z)) T)
        (Finset.univ.filter fun q => |out q - (1 : ℕ)| ≤ ε' * (1 : ℕ)) ≤
      Cslib.Quantum.measureProb
        (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (Cslib.Quantum.marked z)) T)
        (Finset.univ.filter fun q => outBool q = target (pairOf z).2) := by
      simp only [Cslib.Quantum.measureProb]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    exact hK.trans hmono
  have hm : ∀ p ∈ R, M ≤ (R.filter fun q => q.1 = p.1).card := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    have heq : (R.filter fun q => q.1 = (pairOf z).1) = R := by
      rw [Finset.filter_eq_self]
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨w, _, rfl⟩
      rfl
    rw [heq, Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin]
  have hm' : ∀ p ∈ R, 1 ≤ (R.filter fun q => q.2 = p.2).card := by
    intro p hp
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hL : ∀ p ∈ R, ∀ qIdx, p.1 qIdx ≠ p.2 qIdx →
      (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.1 = p.1).card *
        (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.2 = p.2).card ≤ 2 := by
    intro p hp qIdx _
    rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
    have hleft : (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.1 = (pairOf z).1).card ≤ 2 := by
      have hsub : (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.1 = (pairOf z).1) ⊆
          ({pairOf (tkStripOf qIdx.1), pairOf (tkStripOf qIdx.2)} : Finset _) := by
        intro q hq
        obtain ⟨hqR, hqne, _⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_image.mp hqR with ⟨w, _, rfl⟩
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hw1 : w ≠ tkStripOf qIdx.1 := fun h => hnot.1 (congrArg pairOf h)
        have hw2 : w ≠ tkStripOf qIdx.2 := fun h => hnot.2 (congrArg pairOf h)
        have heq1 : (fun _ : Fin M => false) (tkStripOf qIdx.1) =
            Cslib.Quantum.marked w (tkStripOf qIdx.1) := by
          simp [Cslib.Quantum.marked, Ne.symm hw1]
        have heq2 : (fun _ : Fin M => false) (tkStripOf qIdx.2) =
            Cslib.Quantum.marked w (tkStripOf qIdx.2) := by
          simp [Cslib.Quantum.marked, Ne.symm hw2]
        exact hqne (tkInputOracle_eq_of_eq_at_strips qIdx heq1 heq2)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hright : (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.2 = (pairOf z).2).card ≤ 1 := by
      have hsub : (R.filter fun q => q.1 qIdx ≠ q.2 qIdx ∧ q.2 = (pairOf z).2) ⊆
          {pairOf z} := by
        intro q hq
        obtain ⟨hqR, _, hq2⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_image.mp hqR with ⟨w, _, rfl⟩
        have hwz : w = z := tkInputOracle_marked_injective hM hq2
        simp [hwz]
      exact (Finset.card_le_card hsub).trans (by simp)
    exact Nat.mul_le_mul hleft hright
  have hadv := Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value
    step U hψ₀ T outBool target hR_ne hne h1 h2 hξ hm hm' hL
  simpa only [Nat.cast_one, mul_one, Nat.cast_ofNat] using hadv

/-- **Asymptotic Refutation of Theorem 1 (`theorem:rthBetti`, `main.tex:291-300`) and Theorem 2
(`theorem: mainresult`, `main.tex:705-715`)**:
No constant `C : ℝ` allows a quantum algorithm querying the paper's input model (`tkInputOracle M`)
to estimate `β₁` on closed, connected, uniform 6-regular triangulated 2-manifolds to
multiplicative accuracy `ε' = 1/4` with failure probability `ξ = 1/3` (choosing `Γ = 2`, so
`Γ / β₁ ∈ {1, 2}`) in time/query complexity bounded by `C * (log(9M))³`
(which asymptotically dominates
`O(log(1/ξ) * (log(|S₁||S₂|)/ε'²) * (Γ/β₁)² * log(|S₁|) * log log(|S₁|))`
at fixed `ε', ξ, Γ/β₁`). -/
theorem not_polylog_quantum_betti_estimation :
    ¬ ∃ C : ℝ, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
      ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
        (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
        (U : ℕ → Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W →ₗᵢ[ℂ]
          Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W)
        (ψ₀ : Cslib.Quantum.ValueState (TKSimplexIdx M × TKSimplexIdx M) V W)
        (T : ℕ) (out : (TKSimplexIdx M × TKSimplexIdx M) × V × W → ℝ),
        ‖ψ₀‖ = 1 ∧
        (T : ℝ) ≤ C * (Real.log (9 * (M : ℝ))) ^ 3 ∧
        (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (fun _ => false)) T)
          (Finset.univ.filter fun q =>
            |out q - (TauCeti.bettiNumber ℝ
              (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 1 : ℝ)| ≤
            (1 / 4 : ℝ) * (TauCeti.bettiNumber ℝ
              (AbstractSimplicialComplex.Realization (torusOrKlein M (fun _ => false))) 1 : ℝ)) ∧
        (∀ z : Fin M, (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue step U ψ₀ (tkInputOracle M (Cslib.Quantum.marked z)) T)
          (Finset.univ.filter fun q =>
            |out q - (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization
                (torusOrKlein M (Cslib.Quantum.marked z))) 1 : ℝ)| ≤
            (1 / 4 : ℝ) * (TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization
                (torusOrKlein M (Cslib.Quantum.marked z))) 1 : ℝ))) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 1
  let K : ℕ := Nat.ceil (4 * 10 ^ 6 * C') + 3
  let M : ℕ := K ^ 8
  have hK3 : 3 ≤ K := by omega
  have hM : 3 ≤ M := by
    have : 3 ≤ K ^ 1 := by simpa using hK3
    exact this.trans (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 8))
  have : NeZero M := ⟨by omega⟩
  obtain ⟨V, W, _, _, step, U, ψ₀, T, out, hψ₀, hT_ub, hTorus, hKlein⟩ := hC M hM
  have hlb := quantum_query_lower_bound_betti_one hM step U hψ₀ T out (ε' := 1 / 4) (ξ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num; exact hTorus) (fun z => by norm_num; exact hKlein z)
  have hconst : (1 / 20 : ℝ) ≤ 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
    have hsq : Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) ≤ 19 / 40 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hsqrtM : Real.sqrt (M : ℝ) = (K : ℝ) ^ 4 := by
    have hMcast : (M : ℝ) = ((K : ℝ) ^ 4) ^ 2 := by
      dsimp only [M]; push_cast; ring
    rw [hMcast, Real.sqrt_sq (by positivity)]
  have hlb' : (1 / 20 : ℝ) * (K : ℝ) ^ 4 ≤ 2 * (T : ℝ) * Real.sqrt 2 := by
    have h1 := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg (M : ℝ))
    rw [hsqrtM] at h1 hlb
    linarith
  have hlog_ub : Real.log (9 * (M : ℝ)) ≤ 16 * (K : ℝ) := by
    have h9le : (9 : ℝ) * (M : ℝ) ≤ (2 * (K : ℝ)) ^ 8 := by
      dsimp only [M]
      push_cast
      rw [mul_pow]
      have h28 : (9 : ℝ) ≤ 2 ^ 8 := by norm_num
      have hK8 : (0 : ℝ) ≤ (K : ℝ) ^ 8 := by positivity
      nlinarith
    have hpos : 0 < (9 : ℝ) * (M : ℝ) := by positivity
    have hKpos : 0 < 2 * (K : ℝ) := by positivity
    have h1 : Real.log (9 * (M : ℝ)) ≤ Real.log ((2 * (K : ℝ)) ^ 8) :=
      Real.log_le_log hpos h9le
    rw [Real.log_pow] at h1
    norm_num at h1
    have h2 : Real.log (2 * (K : ℝ)) ≤ 2 * (K : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hKpos]
    linarith
  have hlog_nn : 0 ≤ Real.log (9 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hT_ub' : (T : ℝ) ≤ C' * (16 * (K : ℝ)) ^ 3 := by
    calc
      (T : ℝ) ≤ C * (Real.log (9 * (M : ℝ))) ^ 3 := hT_ub
      _ ≤ C' * (Real.log (9 * (M : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_nn 3)
      _ ≤ C' * (16 * (K : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_ub 3) (by positivity)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hcomb : (1 / 20 : ℝ) * (K : ℝ) ^ 4 ≤ 4 * C' * (16 * (K : ℝ)) ^ 3 := by
    have h1 : 2 * (T : ℝ) * Real.sqrt 2 ≤ 4 * (T : ℝ) := by nlinarith
    have h2 : 4 * (T : ℝ) ≤ 4 * (C' * (16 * (K : ℝ)) ^ 3) := by linarith
    linarith
  have hK_big : 4 * 10 ^ 6 * C' < (K : ℝ) := by
    have hceil : 4 * 10 ^ 6 * C' ≤ (Nat.ceil (4 * 10 ^ 6 * C') : ℝ) := Nat.le_ceil _
    have hKdef : (K : ℝ) = (Nat.ceil (4 * 10 ^ 6 * C') : ℝ) + 3 := by
      dsimp only [K]; push_cast; rfl
    linarith
  have hKpos : (0 : ℝ) < K := by positivity
  have hK3pos : (0 : ℝ) < (K : ℝ) ^ 3 := pow_pos hKpos 3
  have hcontra : 4 * C' * (16 * (K : ℝ)) ^ 3 < (1 / 20 : ℝ) * (K : ℝ) ^ 4 := by
    have h1 : 4 * C' * (16 * (K : ℝ)) ^ 3 = (16384 * C') * (K : ℝ) ^ 3 := by ring
    have h2 : (1 / 20 : ℝ) * (K : ℝ) ^ 4 = ((1 / 20 : ℝ) * (K : ℝ)) * (K : ℝ) ^ 3 := by ring
    rw [h1, h2]
    have hcoeff : 16384 * C' < (1 / 20 : ℝ) * (K : ℝ) := by
      have hC'pos : 1 ≤ C' := le_max_right _ _
      linarith
    exact mul_lt_mul_of_pos_right hcoeff hK3pos
  linarith

end QuantumQueryLowerBound

end

end Papers.arxiv_2309_10800
