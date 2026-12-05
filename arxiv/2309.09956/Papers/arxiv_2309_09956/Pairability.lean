module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.LOCC
public import Papers.arxiv_2309_09956.StabilizerStates

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum state `k`-pairability, upper bounds, vertex-minor universality, and robustness

Formalizes Definitions 1 and 3, Propositions 1, 2, 4, and 8, Corollaries 1, 2, and 3, and the
small-graph / connectivity characterizations of Nathan Claudet, Mehdi Mhalla, and Simon Perdrix,
*Small $k$-pairable states* (`arXiv:2309.09956`, Sections 2, 3, 4, 5, and 6).

## Main definitions

* `Papers.arxiv_2309_09956.IsKPairable`: Definition 1 (`def:pairability`, `main.tex:127-130`).
* `Papers.arxiv_2309_09956.IsKPairableCLOCC`: CLOCC `k`-pairability (`main.tex:294`).
* `Papers.arxiv_2309_09956.embedStateWithPlus`: embedding a `|K|`-qubit state `φ` on `K ⊆ V`
  tensored with `|+⟩` on `V \ K`.
* `Papers.arxiv_2309_09956.IsRobustKPairable`: Definition 3 (`main.tex:585-587`).

## Main results

* `Papers.arxiv_2309_09956.two_mul_le_card_localSupport_of_isKPairable`: Proposition 1
  (`prop:upperbound`, `main.tex:233-247`).
* `Papers.arxiv_2309_09956.not_isKPairable_ceil_localMinDegree_div_two_succ`: Corollary 1
  (`cor:deltaloc`, `main.tex:254-262`).
* `Papers.arxiv_2309_09956.not_isKPairable_ceil_vertexCoverNum_add_logb_div_four_succ`:
  Corollary 2 (`cor:vertexcover`, `main.tex:273-280`).
* `Papers.arxiv_2309_09956.isKPairableCLOCC_iff_all_perfectMatching_vertexMinor`: Proposition 2
  (`prop:cond_k_pairaibility`, `main.tex:292-295`).
* `Papers.arxiv_2309_09956.canTransformCLOCC_stabilizerState_of_isVertexMinorUniversal`:
  Proposition 4 (`main.tex:470-472`).
* `Papers.arxiv_2309_09956.isKPairableCLOCC_of_isVertexMinorUniversal_two_mul` and
  `Papers.arxiv_2309_09956.isKPairable_of_isVertexMinorUniversal_two_mul`: Corollary 3
  (`main.tex:478-480`).
* `Papers.arxiv_2309_09956.isRobustKPairable_of_isVertexMinorUniversal`: Proposition 8
  (`main.tex:591-605`).
* `Papers.arxiv_2309_09956.isKPairable_one_iff_connected`: `|G⟩` is `1`-pairable iff `G` is
  connected (`main.tex:136`).
-/

public section

namespace Papers.arxiv_2309_09956

open Matrix Finset Cslib.Quantum SimpleGraph

section PairabilityDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 1 (`def:pairability`, `main.tex:127-130`)**: An `n`-qubit quantum state `ψ` is
`k`-pairable (`2 * k ≤ n`, `main.tex:122`) if for every matching `π` of size `k` on `V`, there is
a LOCC protocol transforming `|ψ⟩⟨ψ|` into `|π⟩⟨π|`. -/
def IsKPairable (ψ : EuclideanSpace ℂ (V → Bool)) (k : ℕ) : Prop :=
  2 * k ≤ Fintype.card V ∧
    ∀ π : SimpleGraph V, IsMatchingGraph π k → CanTransformLOCC (pureState ψ) (graphState π)

/-- A quantum state `ψ` is `k`-pairable by CLOCC protocols (`main.tex:294`). -/
def IsKPairableCLOCC (ψ : EuclideanSpace ℂ (V → Bool)) (k : ℕ) : Prop :=
  2 * k ≤ Fintype.card V ∧
    ∀ π : SimpleGraph V, IsMatchingGraph π k → CanTransformCLOCC (pureState ψ) (graphState π)

theorem IsKPairable.le_card {ψ : EuclideanSpace ℂ (V → Bool)} {k : ℕ}
    (h : IsKPairable ψ k) : 2 * k ≤ Fintype.card V := h.1

theorem IsKPairable.canTransform {ψ : EuclideanSpace ℂ (V → Bool)} {k : ℕ}
    (h : IsKPairable ψ k) {π : SimpleGraph V} (hπ : IsMatchingGraph π k) :
    CanTransformLOCC (pureState ψ) (graphState π) := h.2 π hπ

theorem IsKPairableCLOCC.toLOCC {ψ : EuclideanSpace ℂ (V → Bool)} {k : ℕ}
    (h : IsKPairableCLOCC ψ k) : IsKPairable ψ k :=
  ⟨h.1, fun π hπ => (h.2 π hπ).toLOCC⟩

/-- Monotonicity of `k`-pairability: if `ψ` is `k`-pairable and `k' ≤ k`, then `ψ` is
`k'`-pairable (extend any `k'`-matching to a `k`-matching and `Z`-delete the extra vertices). -/
theorem IsKPairable.mono {ψ : EuclideanSpace ℂ (V → Bool)} {k k' : ℕ}
    (h : IsKPairable ψ k) (hle : k' ≤ k) : IsKPairable ψ k' := by
  have hcard := h.le_card
  refine ⟨by omega, fun π' hπ' => ?_⟩
  let M' := matchedVertices π'
  have hM'card : M'.card = 2 * k' := hπ'.card_matchedVertices
  let R := Finset.univ \ M'
  have hRcard : 2 * (k - k') ≤ R.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hM'card]; omega
  obtain ⟨E_extra, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hRcard
  have hdisj : Disjoint M' E_extra :=
    Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
  obtain ⟨H_extra, hH_extra⟩ := exists_isMatchingGraph_of_two_mul_le (V := E_extra)
    (by rw [Fintype.card_coe, hEcard])
  let π : SimpleGraph V := {
    Adj := fun u v => π'.Adj u v ∨
      ∃ (hu : u ∈ E_extra) (hv : v ∈ E_extra), H_extra.Adj ⟨u, hu⟩ ⟨v, hv⟩
    symm := ⟨fun _ _ h => by
      rcases h with h | ⟨hu, hv, hadj⟩
      · exact Or.inl ((π'.adj_comm _ _).mp h)
      · exact Or.inr ⟨hv, hu, (H_extra.adj_comm _ _).mp hadj⟩⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨hu, _, hadj⟩
      · exact π'.loopless.irrefl u h
      · exact H_extra.loopless.irrefl ⟨u, hu⟩ hadj⟩
  }
  have hπ_match : IsMatchingGraph π k := by
    refine IsMatchingGraph.mk ?_ ?_
    · have hdisjE : Disjoint π'.edgeSet (Sym2.map Subtype.val '' H_extra.edgeSet) := by
        rw [Set.disjoint_left]
        intro e he1 he2
        obtain ⟨e', he', rfl⟩ := he2
        induction e' using Sym2.ind with
        | _ a b =>
          have haM : a.1 ∈ M' := (hπ'.mem_matchedVertices_iff a.1).mpr ⟨b.1, he1⟩
          exact Finset.disjoint_left.mp hdisj haM a.2
      have hunion : π.edgeSet = π'.edgeSet ∪ Sym2.map Subtype.val '' H_extra.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image, π]
          constructor
          · rintro (h | ⟨ha, hb, hadj⟩)
            · exact Or.inl h
            · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, rfl⟩
          · rintro (h | ⟨e', he', hEq⟩)
            · exact Or.inl h
            · induction e' using Sym2.ind with
              | _ x y =>
                have hsym : s(x.1, y.1) = s(a, b) := hEq
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr ⟨x.2, y.2, he'⟩
                · exact Or.inr ⟨y.2, x.2, (H_extra.adj_comm _ _).mp he'⟩
      rw [hunion, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        hπ'.edgeSet_ncard, hH_extra.edgeSet_ncard]
      omega
    · intro u
      by_cases huE : u ∈ E_extra
      · have huM : u ∉ M' := Finset.disjoint_right.mp hdisj huE
        have hnoπ' : ∀ w, ¬ π'.Adj u w := fun w huw =>
          huM ((hπ'.mem_matchedVertices_iff u).mpr ⟨w, huw⟩)
        have hsub : π.neighborSet u = Subtype.val '' H_extra.neighborSet ⟨u, huE⟩ := by
          ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, π]
          constructor
          · rintro (h | ⟨_, hwE, hadj⟩)
            · exact absurd h (hnoπ' w)
            · exact ⟨⟨w, hwE⟩, hadj, rfl⟩
          · rintro ⟨⟨w, hwE⟩, hadj, rfl⟩
            exact Or.inr ⟨huE, hwE, hadj⟩
        rw [hsub, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact hH_extra.neighborSet_ncard_le ⟨u, huE⟩
      · have hsub : π.neighborSet u = π'.neighborSet u := by
          ext w; simp only [SimpleGraph.mem_neighborSet, π]
          exact ⟨fun h => h.resolve_right fun ⟨hu, _, _⟩ => huE hu, Or.inl⟩
        rw [hsub]; exact hπ'.neighborSet_ncard_le u
  have h1 : CanTransformLOCC (pureState ψ) (graphState π) := h.2 π hπ_match
  have hdel_eq : deleteVertices π E_extra.toList = π' := by
    ext u v
    rw [deleteVertices_adj]
    simp only [Finset.mem_toList, π]
    constructor
    · rintro ⟨huE, _, h | ⟨hu', _, _⟩⟩
      · exact h
      · exact absurd hu' huE
    · intro huv
      have huM : u ∈ M' := (hπ'.mem_matchedVertices_iff u).mpr ⟨v, huv⟩
      have hvM : v ∈ M' := (hπ'.mem_matchedVertices_iff v).mpr ⟨u, (π'.adj_comm _ _).mp huv⟩
      exact ⟨Finset.disjoint_left.mp hdisj huM, Finset.disjoint_left.mp hdisj hvM, Or.inl huv⟩
  have h2 : CanTransformCLOCC (pureState (graphState π)) (graphState π') := by
    rw [← hdel_eq]; exact canTransformCLOCC_deleteVertices π E_extra.toList
  exact h1.trans h2.toLOCC

/-- Embed a `|K|`-qubit state `φ` on `K ⊆ V` into `V` by tensoring with `|+⟩` on `V \ K`. -/
noncomputable def embedStateWithPlus (K : Finset V) (φ : EuclideanSpace ℂ (K → Bool)) :
    EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun x : V → Bool =>
    φ.ofLp (fun v => x v.1) *
      (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp (fun v => x v.1)

/-- **Definition 3 (`main.tex:585-587`)**: A `k`-pairable state `ψ` on `V` is `m`-robust if for
every subset `M ⊆ V` of size at most `m` and every matching `π` of size `k` on `V \ M`, there is
a LOCC protocol transforming `Tr_M(|ψ⟩⟨ψ|)` into `|π⟩⟨π|`. -/
def IsRobustKPairable (ψ : EuclideanSpace ℂ (V → Bool)) (m k : ℕ) : Prop :=
  IsKPairable ψ k ∧
    ∀ (M : Finset V), M.card ≤ m →
      ∀ (π : SimpleGraph { v : V // v ∉ M }), IsMatchingGraph π k →
        CanTransformLOCC (partialTraceOn M (pureState ψ)) (graphState π)

end PairabilityDefs

section UpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every singular `2 × 2` complex matrix has rank `≤ 1` (outer product `α ⊗ β`). -/
private theorem exists_outer_of_det_eq_zero (A : Matrix Bool Bool ℂ)
    (hdet : A false false * A true true - A false true * A true false = 0) :
    ∃ α β : Bool → ℂ, ∀ i j : Bool, A i j = α i * β j := by
  by_cases h00 : A false false ≠ 0
  · refine ⟨fun i => if i then A true false / A false false else 1, A false, fun i j => ?_⟩
    cases i <;> cases j
    · simp
    · simp
    · simp only [↓reduceIte]; field_simp [h00]
    · simp only [↓reduceIte]; field_simp [h00]; linear_combination hdet
  · push Not at h00
    by_cases h01 : A false true ≠ 0
    · refine ⟨fun i => if i then A true true / A false true else 1, A false, fun i j => ?_⟩
      cases i <;> cases j
      · simp
      · simp
      · simp only [↓reduceIte, h00, mul_zero]
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h01
      · simp only [↓reduceIte]; field_simp [h01]
    · push Not at h01
      refine ⟨fun i => if i then 1 else 0, A true, fun i j => ?_⟩
      cases i <;> cases j <;> simp [h00, h01]

/-- Explicit inverse of a nonsingular `2 × 2` complex matrix. -/
private noncomputable def inv2x2 (A : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (A false false * A true true - A false true * A true false)⁻¹ •
    Matrix.of fun i j => match i, j with
      | false, false => A true true
      | false, true => -A false true
      | true, false => -A true false
      | true, true => A false false

private theorem mul_inv2x2 (A : Matrix Bool Bool ℂ)
    (hd : A false false * A true true - A false true * A true false ≠ 0) :
    A * inv2x2 A = 1 := by
  ext i j
  cases i <;> cases j
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    field_simp [hd]; ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Bool.true_eq_false, ↓reduceIte]
    ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    have h1 : A true true * ((A false false * A true true - A false true * A true false)⁻¹ *
          A false false) +
        A true false * ((A false false * A true true - A false true * A true false)⁻¹ *
          -A false true) =
        (A false false * A true true - A false true * A true false)⁻¹ *
          (A false false * A true true - A false true * A true false) := by ring
    rw [h1, inv_mul_cancel₀ hd]

private theorem inv2x2_mul (A : Matrix Bool Bool ℂ)
    (hd : A false false * A true true - A false true * A true false ≠ 0) :
    inv2x2 A * A = 1 := by
  ext i j
  cases i <;> cases j
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    field_simp [hd]; ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Bool.true_eq_false, ↓reduceIte]
    ring
  · simp only [Matrix.mul_apply, inv2x2, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    field_simp [hd]; ring

/-- **Proposition 1 (`prop:upperbound`, `main.tex:233-247`)**: If `ψ` is `k`-pairable and `U` is a
local unitary with `tensorOp U ≠ 1` and `tensorOp U *ᵥ ψ = ψ`, then `2 * k ≤ |supp(U)|`. -/
theorem two_mul_le_card_localSupport_of_isKPairable
    (ψ : EuclideanSpace ℂ (V → Bool)) (k : ℕ) (hpair : IsKPairable ψ k)
    (U : V → Matrix Bool Bool ℂ) (hU : ∀ v, U v ∈ unitaryGroup Bool ℂ)
    (hUne : tensorOp U ≠ 1)
    (hfix : tensorOp U *ᵥ ψ.ofLp = ψ.ofLp) :
    2 * k ≤ (localSupport U).card := by
  by_cases hk0 : k = 0
  · subst hk0; omega
  by_contra hlt
  push Not at hlt
  -- First show `localSupport U` is nonempty (otherwise `tensorOp U = c₀ • 1`, forcing `c₀ = 1`).
  have hsupp_ne : (localSupport U).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hphase : ∀ v, ∃ c : ℂ, ‖c‖ = 1 ∧ U v = c • (1 : Matrix Bool Bool ℂ) := fun v => by
      have hv : v ∉ localSupport U := by rw [hempty]; exact Finset.notMem_empty v
      rw [mem_localSupport_iff, not_not, isPhaseMultiple_iff] at hv
      exact hv
    let c : V → ℂ := fun v => (hphase v).choose
    have hc_eq : ∀ v, U v = c v • (1 : Matrix Bool Bool ℂ) := fun v => (hphase v).choose_spec.2
    have hU_scalar : tensorOp U = (∏ v : V, c v) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
      ext x y
      simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ∏ v : V, U v (x v) (y v) =
          (∏ v : V, c v) * ∏ v : V, (1 : Matrix Bool Bool ℂ) (x v) (y v) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ => by rw [hc_eq v]; rfl
      rw [h1, ← tensorOp_apply (fun _ : V => (1 : Matrix Bool Bool ℂ)), tensorOp_one]
    -- Show `ψ ≠ 0` using any matching `π` of size `k`.
    obtain ⟨π₀, hπ₀⟩ := exists_isMatchingGraph_of_two_mul_le (V := V) hpair.1
    obtain ⟨P, hP⟩ := (hpair.2 π₀ hπ₀).exists_protocol
    obtain ⟨M₀, c₀, hc₀ne, hM₀⟩ := P.exists_product_kraus_mulVec_eq_smul (norm_graphState π₀) hP
    have hψne : ψ.ofLp ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero] at hM₀
      have h1 := congrFun hM₀ (fun _ => false)
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, graphState_apply] at h1
      have hs : (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity :
          (0 : ℝ) < (2 : ℝ) ^ Fintype.card V)))
      have hp : (-1 : ℂ) ^ inducedEdgeCount π₀ (fun _ => false) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      exact mul_ne_zero hc₀ne (mul_ne_zero hs hp) h1.symm
    rw [hU_scalar, Matrix.smul_mulVec, Matrix.one_mulVec] at hfix
    have hex : ∃ x, ψ.ofLp x ≠ 0 := by
      by_contra hall; push Not at hall; exact hψne (funext hall)
    obtain ⟨x, hx⟩ := hex
    have hprod1 : ∏ v : V, c v = 1 := by
      have hx' := congrFun hfix x
      simp only [Pi.smul_apply, smul_eq_mul] at hx'
      exact mul_right_cancel₀ hx (by rw [hx', one_mul])
    rw [hprod1, one_smul] at hU_scalar
    exact hUne hU_scalar
  -- Pick a matching `π` of size `k` covering `localSupport U` with a crossing edge `(u₁, v₁)`.
  obtain ⟨π, u₁, v₁, hπ, hcov, hu₁S, hv₁S, huv₁⟩ :=
    exists_matching_covering_and_crossing hsupp_ne hlt hpair.1
  obtain ⟨P, hP⟩ := (hpair.2 π hπ).exists_protocol
  obtain ⟨M, c, hcne, hM⟩ := P.exists_product_kraus_mulVec_eq_smul (norm_graphState π) hP
  -- Step 1: For every matched vertex `u ∈ matchedVertices π`, `M u` is invertible (`det ≠ 0`).
  let C := matchedVertices π
  have hdet_ne : ∀ u ∈ C,
      M u false false * M u true true - M u false true * M u true false ≠ 0 := by
    intro u huC hdet0
    obtain ⟨w, huw⟩ := (hπ.mem_matchedVertices_iff u).mp huC
    obtain ⟨α, β, hAB⟩ := exists_outer_of_det_eq_zero (M u) hdet0
    let φ₁ : (({u} : Finset V) → Bool) → ℂ := fun z => α (z ⟨u, Finset.mem_singleton_self u⟩)
    let φ₂ : ({ v : V // v ∉ ({u} : Finset V) } → Bool) → ℂ := fun t =>
      ∑ y : V → Bool, β (y u) * (∏ v : { v : V // v ∉ ({u} : Finset V) }, M v.1 (t v) (y v.1)) *
        ψ.ofLp y
    have hfac : ∀ x : V → Bool, c * (graphState π).ofLp x =
        φ₁ (fun v => x v.1) * φ₂ (fun v => x v.1) := by
      intro x
      have hx := congrFun hM x
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      simp only [Matrix.mulVec, dotProduct, tensorOp_apply, φ₁, φ₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hprod : ∏ v : V, M v (x v) (y v) =
          M u (x u) (y u) * ∏ v : { v : V // v ∉ ({u} : Finset V) }, M v.1 (x v.1) (y v.1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun v => M v (x v) (y v)) (Finset.mem_univ u)]
        congr 1
        refine Finset.prod_bij (fun v hv => ⟨v, by simpa using (Finset.mem_erase.mp hv).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          (fun _ _ => rfl)
        intro ⟨v, hv⟩ _
        exact ⟨v, Finset.mem_erase.mpr ⟨by simpa using hv, Finset.mem_univ v⟩, rfl⟩
      rw [hprod, hAB]; ring
    exact not_factor_graphState_of_crossing_edge π {u} huw (Finset.mem_singleton_self u)
      (by simp [(π.ne_of_adj huw).symm]) hcne φ₁ φ₂ hfac
  -- Step 2: Construct `W = M_C U M_C⁻¹` fixing `|π⟩`.
  let M_C : V → Matrix Bool Bool ℂ := fun v => if v ∈ C then M v else 1
  let M_Cinv : V → Matrix Bool Bool ℂ := fun v => if v ∈ C then inv2x2 (M v) else 1
  let M_rest : V → Matrix Bool Bool ℂ := fun v => if v ∈ C then 1 else M v
  let W : V → Matrix Bool Bool ℂ := fun v => M_C v * U v * M_Cinv v
  have hM_split : tensorOp M = tensorOp M_C * tensorOp M_rest := by
    rw [tensorOp_mul]; congr 1; funext v; by_cases hv : v ∈ C <;> simp [M_C, M_rest, hv]
  have hM_Cinv_mul : tensorOp M_Cinv * tensorOp M_C = 1 := by
    rw [tensorOp_mul]
    have h1 : (fun v => M_Cinv v * M_C v) = fun _ => 1 := funext fun v => by
      by_cases hv : v ∈ C
      · simp only [M_Cinv, M_C, hv, ↓reduceIte]; exact inv2x2_mul (M v) (hdet_ne v hv)
      · simp [M_Cinv, M_C, hv]
    rw [h1, tensorOp_one]
  have hM_rest_comm : tensorOp M_rest * tensorOp U = tensorOp U * tensorOp M_rest := by
    rw [tensorOp_mul, tensorOp_mul]; congr 1; funext v
    by_cases hv : v ∈ C
    · simp [M_rest, hv]
    · have hvS : v ∉ localSupport U := fun h => hv (hcov h)
      rw [mem_localSupport_iff, not_not, isPhaseMultiple_iff] at hvS
      obtain ⟨μ, _, hUv⟩ := hvS
      simp [M_rest, hv, hUv]
  have hW_fix : tensorOp W *ᵥ (graphState π).ofLp = (graphState π).ofLp := by
    have h1 : tensorOp W *ᵥ (c • (graphState π).ofLp) = c • (graphState π).ofLp := by
      rw [← hM, Matrix.mulVec_mulVec, hM_split]
      have hprod : tensorOp W * (tensorOp M_C * tensorOp M_rest) =
          tensorOp M_C * tensorOp M_rest * tensorOp U := by
        calc tensorOp W * (tensorOp M_C * tensorOp M_rest)
            = (tensorOp M_C * tensorOp U * tensorOp M_Cinv) * (tensorOp M_C * tensorOp M_rest) := by
              congr 1; simp only [W, ← tensorOp_mul]
          _ = tensorOp M_C * tensorOp U * (tensorOp M_Cinv * tensorOp M_C) * tensorOp M_rest := by
              simp only [Matrix.mul_assoc]
          _ = tensorOp M_C * (tensorOp U * tensorOp M_rest) := by
              rw [hM_Cinv_mul, mul_one, Matrix.mul_assoc]
          _ = tensorOp M_C * (tensorOp M_rest * tensorOp U) := by rw [← hM_rest_comm]
          _ = tensorOp M_C * tensorOp M_rest * tensorOp U := by simp only [Matrix.mul_assoc]
      rw [hprod, ← Matrix.mulVec_mulVec, hfix, ← hM_split, hM]
    rw [Matrix.mulVec_smul] at h1
    have := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hcne] using this
  -- Step 3: Restrict `W |π⟩ = |π⟩` to the pair `{u₁, v₁}` (no crossing edges in `π`).
  let A : Finset V := {u₁, v₁}
  have hno_cross : ∀ a ∈ A, ∀ b ∉ A, ¬ π.Adj a b := by
    intro a ha b hb hab
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    push Not at hb
    rcases ha with ha | ha
    · rw [ha] at hab
      have hdegu := hπ.neighborSet_ncard_le u₁
      have hsub : ({v₁, b} : Set V) ⊆ π.neighborSet u₁ := by
        intro x hx; rcases hx with rfl | rfl
        · exact huv₁
        · exact hab
      have h2 : 2 ≤ (π.neighborSet u₁).ncard := by
        calc 2 = ({v₁, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.2)).symm
          _ ≤ (π.neighborSet u₁).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · rw [ha] at hab
      have hdegv := hπ.neighborSet_ncard_le v₁
      have hsub : ({u₁, b} : Set V) ⊆ π.neighborSet v₁ := by
        intro x hx; rcases hx with rfl | rfl
        · exact (π.adj_comm _ _).mp huv₁
        · exact hab
      have h2 : 2 ≤ (π.neighborSet v₁).ncard := by
        calc 2 = ({u₁, b} : Set V).ncard := (Set.ncard_pair (Ne.symm hb.1)).symm
          _ ≤ (π.neighborSet v₁).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
  -- `W v₁` is scalar because `v₁ ∉ localSupport U`.
  have hv₁_phase : ∃ μ : ℂ, ‖μ‖ = 1 ∧ W v₁ = μ • (1 : Matrix Bool Bool ℂ) := by
    rw [mem_localSupport_iff, not_not, isPhaseMultiple_iff] at hv₁S
    obtain ⟨μ, hμ, hUv₁⟩ := hv₁S
    refine ⟨μ, hμ, ?_⟩
    have hv₁C : v₁ ∈ C := (hπ.mem_matchedVertices_iff v₁).mpr ⟨u₁, (π.adj_comm _ _).mp huv₁⟩
    simp only [W, hUv₁, M_C, M_Cinv, hv₁C, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, mul_one]
    rw [mul_inv2x2 (M v₁) (hdet_ne v₁ hv₁C)]
  obtain ⟨μ, hμnorm, hWv₁⟩ := hv₁_phase
  have hμne : μ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hμnorm; norm_num at hμnorm
  -- Factor `(tensorOp W *ᵥ |π⟩) x = (W_A *ᵥ |π[A]⟩) x|_A * (W_C *ᵥ |π[Aᶜ]⟩) x|_{Aᶜ}`.
  let W_A : Matrix (A → Bool) (A → Bool) ℂ := tensorOp (fun w : A => W w.1)
  let W_C : Matrix ({ w : V // w ∉ A } → Bool) ({ w : V // w ∉ A } → Bool) ℂ :=
    tensorOp (fun w : { w : V // w ∉ A } => W w.1)
  have hW_factor : ∀ (z : A → Bool) (t : { w : V // w ∉ A } → Bool),
      (W_A *ᵥ (graphState (π.induce (A : Set V))).ofLp) z *
        (W_C *ᵥ (graphState (π.induce { w : V | w ∉ A })).ofLp) t =
      (graphState (π.induce (A : Set V))).ofLp z *
        (graphState (π.induce { w : V | w ∉ A })).ofLp t := by
    intro z t
    let x := (splitConfig A).symm (z, t)
    have hx := congrFun hW_fix x
    rw [graphState_factor_of_no_crossing_edges π A hno_cross x] at hx
    have hzx : (fun w : (A : Set V) => x w.1) = z :=
      funext fun ⟨w, hw⟩ => splitConfig_symm_of_mem A z t hw
    have htx : (fun w : ({ w : V | w ∉ A } : Set V) => x w.1) = t :=
      funext fun ⟨w, hw⟩ => splitConfig_symm_of_not_mem A z t hw
    rw [hzx, htx] at hx
    rw [← hx]
    simp only [Matrix.mulVec, dotProduct, tensorOp_apply, W_A, W_C]
    rw [← Equiv.sum_comp (splitConfig A).symm]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    let y := (splitConfig A).symm (z', t')
    have hzy : (fun w : (A : Set V) => y w.1) = z' :=
      funext fun ⟨w, hw⟩ => splitConfig_symm_of_mem A z' t' hw
    have hty : (fun w : ({ w : V | w ∉ A } : Set V) => y w.1) = t' :=
      funext fun ⟨w, hw⟩ => splitConfig_symm_of_not_mem A z' t' hw
    have hprod : ∏ w : V, W w (x w) (y w) =
        (∏ w : A, W w.1 (z w) (z' w)) * (∏ w : { w : V // w ∉ A }, W w.1 (t w) (t' w)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
      congr 1
      · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩) ?_
        intro w hw
        have hwA : w ∈ A := (Finset.mem_filter.mp hw).2
        simp [x, y, splitConfig_symm_of_mem A _ _ hwA]
      · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩) ?_
        intro w hw
        have hwA : w ∉ A := (Finset.mem_filter.mp hw).2
        simp [x, y, splitConfig_symm_of_not_mem A _ _ hwA]
    change _ = (∏ w : V, W w (x w) (y w)) * (graphState π).ofLp y
    rw [graphState_factor_of_no_crossing_edges π A hno_cross y, hzy, hty, hprod]
    ring
  -- Evaluate at `t₀ = fun _ => false` (where `|π[Aᶜ]⟩ t₀ ≠ 0`) to get `W_A |π[A]⟩ = α • |π[A]⟩`.
  let t₀ : { w : V // w ∉ A } → Bool := fun _ => false
  have ht₀_ne : (graphState (π.induce { w : V | w ∉ A })).ofLp t₀ ≠ 0 := by
    rw [graphState_apply]
    refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ({ w : V | w ∉ A } : Set V) := by positivity
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h2pos)))
  let β := (W_C *ᵥ (graphState (π.induce { w : V | w ∉ A })).ofLp) t₀ /
    (graphState (π.induce { w : V | w ∉ A })).ofLp t₀
  have hβ_eq : ∀ z : A → Bool,
      β * (W_A *ᵥ (graphState (π.induce (A : Set V))).ofLp) z =
        (graphState (π.induce (A : Set V))).ofLp z := by
    intro z
    have hz := hW_factor z t₀
    dsimp only [β]
    field_simp [ht₀_ne]
    linear_combination hz
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hz0 := hβ_eq (fun _ => false)
    rw [h0, zero_mul] at hz0
    rw [graphState_apply] at hz0
    have hne : (((Real.sqrt ((2 : ℝ) ^ Fintype.card (A : Set V)))⁻¹ : ℝ) : ℂ) *
        (-1 : ℂ) ^ inducedEdgeCount (π.induce (A : Set V)) (fun _ => false) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity :
        (0 : ℝ) < (2 : ℝ) ^ Fintype.card (A : Set V))))) (pow_ne_zero _ (by norm_num))
    exact hne hz0.symm
  -- Write out the 4 basis elements of `A → Bool` on `{u₁, v₁}` (`u₁ ≠ v₁`, `π.Adj u₁ v₁`)!
  have huv_ne : u₁ ≠ v₁ := π.ne_of_adj huv₁
  have hu₁A : u₁ ∈ A := Finset.mem_insert_self u₁ {v₁}
  have hv₁A : v₁ ∈ A := Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  let mkCfg (a b : Bool) : A → Bool := fun w => if w.1 = u₁ then a else b
  have hA_card : Fintype.card (A : Set V) = 2 := by
    change Fintype.card A = 2
    rw [Fintype.card_coe]; exact Finset.card_pair huv_ne
  have hA_amp : ∀ a b : Bool,
      (graphState (π.induce (A : Set V))).ofLp (mkCfg a b) =
        (((Real.sqrt ((2 : ℝ) ^ Fintype.card (A : Set V)))⁻¹ : ℝ) : ℂ) *
          if a && b then -1 else 1 := by
    intro a b
    rw [graphState_apply]
    congr 1
    have hcnt : inducedEdgeCount (π.induce (A : Set V)) (mkCfg a b) = if a && b then 1 else 0 := by
      classical
      rw [inducedEdgeCount_eq]
      have hset : ({ e : Sym2 (A : Set V) | e ∈ (π.induce (A : Set V)).edgeSet ∧
          ∀ w ∈ e, mkCfg a b w = true }) =
          if a && b then {s(⟨u₁, hu₁A⟩, ⟨v₁, hv₁A⟩)} else ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          have hxA : x = ⟨u₁, hu₁A⟩ ∨ x = ⟨v₁, hv₁A⟩ := by
            rcases Finset.mem_insert.mp x.2 with hx | hx
            · left; exact Subtype.ext hx
            · right; exact Subtype.ext (Finset.mem_singleton.mp hx)
          have hyA : y = ⟨u₁, hu₁A⟩ ∨ y = ⟨v₁, hv₁A⟩ := by
            rcases Finset.mem_insert.mp y.2 with hy | hy
            · left; exact Subtype.ext hy
            · right; exact Subtype.ext (Finset.mem_singleton.mp hy)
          cases a <;> cases b <;>
            rcases hxA with rfl | rfl <;> rcases hyA with rfl | rfl
          all_goals
            simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
              Sym2.mem_iff, forall_eq_or_imp, forall_eq, mkCfg, huv_ne, huv_ne.symm, huv₁,
              (π.adj_comm _ _).mp huv₁, SimpleGraph.irrefl, ↓reduceIte, Bool.false_eq_true,
              Bool.and_false, Bool.and_true, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              Sym2.eq_iff, Subtype.mk.injEq, and_self, and_false, and_true, or_self, or_true]
      rw [hset]
      cases a <;> cases b <;> simp
    rw [hcnt]; cases a <;> cases b <;> simp
  have hW_A_eval : ∀ a b : Bool,
      (W_A *ᵥ (graphState (π.induce (A : Set V))).ofLp) (mkCfg a b) =
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card (A : Set V)))⁻¹ : ℝ) : ℂ) * μ *
        (W u₁ a false * 1 + W u₁ a true * (if b then -1 else 1)) := by
    intro a b
    have hsum4 : ∑ y : A → Bool, W_A (mkCfg a b) y * (graphState (π.induce (A : Set V))).ofLp y =
        ∑ p : Bool × Bool, W_A (mkCfg a b) (mkCfg p.1 p.2) *
          (graphState (π.induce (A : Set V))).ofLp (mkCfg p.1 p.2) := by
      let eqv : (Bool × Bool) ≃ (A → Bool) := {
        toFun := fun p => mkCfg p.1 p.2
        invFun := fun y => (y ⟨u₁, hu₁A⟩, y ⟨v₁, hv₁A⟩)
        left_inv := fun ⟨p1, p2⟩ => by simp [mkCfg, huv_ne.symm]
        right_inv := fun y => by
          funext w
          rcases Finset.mem_insert.mp w.2 with hw | hw
          · have : w = ⟨u₁, hu₁A⟩ := Subtype.ext hw; subst this; simp [mkCfg]
          · have : w = ⟨v₁, hv₁A⟩ := Subtype.ext (Finset.mem_singleton.mp hw)
            subst this; simp [mkCfg, huv_ne.symm]
      }
      exact (Equiv.sum_comp eqv _).symm
    change ∑ y : A → Bool, W_A (mkCfg a b) y * (graphState (π.induce (A : Set V))).ofLp y = _
    rw [hsum4, Fintype.sum_prod_type]
    have hWA_entry : ∀ a' b' : Bool,
        W_A (mkCfg a b) (mkCfg a' b') = W u₁ a a' * (if b = b' then μ else 0) := by
      intro a' b'
      dsimp only [W_A]
      rw [tensorOp_apply]
      have hunivA : (Finset.univ : Finset A) = {⟨u₁, hu₁A⟩, ⟨v₁, hv₁A⟩} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Finset.mem_insert.mp w.2 with hw | hw
        · left; exact Subtype.ext hw
        · right; exact Subtype.ext (Finset.mem_singleton.mp hw)
      have hneA : (⟨u₁, hu₁A⟩ : A) ≠ ⟨v₁, hv₁A⟩ := fun h => huv_ne (congrArg Subtype.val h)
      rw [hunivA, Finset.prod_pair hneA]
      cases b <;> cases b' <;> simp [mkCfg, huv_ne.symm, hWv₁]
    simp_rw [hWA_entry, hA_amp]
    cases b <;> simp <;> ring
  -- Evaluate `hβ_eq` at `(false, false)`, `(false, true)`, `(true, false)`, `(true, true)`.
  have hsc_ne : (((Real.sqrt ((2 : ℝ) ^ Fintype.card (A : Set V)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity :
      (0 : ℝ) < (2 : ℝ) ^ Fintype.card (A : Set V))))
  have heq4 : ∀ a b : Bool,
      β * μ * (W u₁ a false + W u₁ a true * (if b then -1 else 1)) = if a && b then -1 else 1 := by
    intro a b
    have h1 := hβ_eq (mkCfg a b)
    rw [hW_A_eval, hA_amp] at h1
    apply mul_left_cancel₀ hsc_ne
    linear_combination h1
  have e00 := heq4 false false
  have e01 := heq4 false true
  have e10 := heq4 true false
  have e11 := heq4 true true
  simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one,
    mul_neg_one] at e00 e01 e10 e11
  let lam : ℂ := (β * μ)⁻¹
  have hβμ_ne : β * μ ≠ 0 := mul_ne_zero hβ_ne hμne
  have hWu₁ : W u₁ = lam • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    cases i <;> cases j
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, lam]
      field_simp [hβμ_ne]; linear_combination (e00 + e01) / 2
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : false ≠ true), smul_eq_mul,
        mul_zero]
      apply mul_left_cancel₀ hβμ_ne; linear_combination (e00 - e01) / 2
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : true ≠ false), smul_eq_mul,
        mul_zero]
      apply mul_left_cancel₀ hβμ_ne; linear_combination (e10 + e11) / 2
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, lam]
      field_simp [hβμ_ne]; linear_combination (e10 - e11) / 2
  -- Conjugate back by `M u₁` to deduce `U u₁ = lam • 1`, contradicting `u₁ ∈ localSupport U`!
  have hu₁C : u₁ ∈ C := (hπ.mem_matchedVertices_iff u₁).mpr ⟨v₁, huv₁⟩
  have hUu₁ : U u₁ = lam • (1 : Matrix Bool Bool ℂ) := by
    have hW_eq : M u₁ * U u₁ * inv2x2 (M u₁) = lam • (1 : Matrix Bool Bool ℂ) := by
      simpa [W, M_C, M_Cinv, hu₁C] using hWu₁
    calc U u₁ = (inv2x2 (M u₁) * M u₁) * U u₁ * (inv2x2 (M u₁) * M u₁) := by
          rw [inv2x2_mul (M u₁) (hdet_ne u₁ hu₁C), one_mul, mul_one]
      _ = inv2x2 (M u₁) * (M u₁ * U u₁ * inv2x2 (M u₁)) * M u₁ := by simp only [Matrix.mul_assoc]
      _ = inv2x2 (M u₁) * (lam • (1 : Matrix Bool Bool ℂ)) * M u₁ := by rw [hW_eq]
      _ = lam • (inv2x2 (M u₁) * M u₁) := by simp
      _ = lam • (1 : Matrix Bool Bool ℂ) := by rw [inv2x2_mul (M u₁) (hdet_ne u₁ hu₁C)]
  have hpm : IsPhaseMultiple (U u₁) 1 :=
    isPhaseMultiple_of_mem_unitaryGroup_eq_smul_one (hU u₁) hUu₁
  exact (mem_localSupport_iff U u₁).mp hu₁S hpm

/-- **Corollary 1 (`cor:deltaloc`, `main.tex:254-262`)**: A graph state `|G⟩` is not
`(⌈δ_loc(G) / 2⌉ + 1)`-pairable. -/
theorem not_isKPairable_ceil_localMinDegree_div_two_succ (G : SimpleGraph V) :
    ¬ IsKPairable (graphState G) (Nat.ceil ((localMinDegree G : ℝ) / 2) + 1) := by
  intro hpair
  by_cases hEmpty : IsEmpty V
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := hpair.1
    omega
  · have hne : Nonempty V := not_isEmpty_iff.mp hEmpty
    obtain ⟨L, hL, hLcard⟩ := @exists_isLocalSet_card_eq_localMinDegree_succ V _ hne G
    obtain ⟨D, hDne, hDL⟩ := (isLocalSet_iff G L).mp hL
    obtain ⟨U, hUunit, hUfix, hUsupp⟩ :=
      exists_localUnitary_stabilizing_graphState_support_eq_localSet G D
    have hUne : tensorOp U ≠ 1 := by
      intro h1
      obtain ⟨v, hvD⟩ := hDne
      have hvL : v ∈ L := by rw [← hDL]; exact subset_localSet G D hvD
      have hvS : v ∈ localSupport U := by rw [hUsupp, hDL]; exact hvL
      -- `tensorOp U = 1` implies every `U v` is scalar (`U v ∝ 1`).
      have hU_phase : IsPhaseMultiple (U v) 1 := by
        -- Evaluate `tensorOp U` at `(x₀, y)` where `x₀ = fun _ => false` and `y = update x₀ v b`.
        let x₀ : V → Bool := fun _ => false
        have hdiag1 : ∏ w : V, U w false false = 1 := by
          have := congrFun (congrFun h1 x₀) x₀
          simpa [tensorOp_apply, x₀] using this
        have hprod_rest_ne : ∏ w ∈ Finset.univ.erase v, U w false false ≠ 0 := by
          intro h0
          rw [← Finset.mul_prod_erase Finset.univ (fun w => U w false false) (Finset.mem_univ v),
            h0, mul_zero] at hdiag1
          exact zero_ne_one hdiag1
        have hdiag_t :
            ∏ w : V, U w (Function.update x₀ v true w) (Function.update x₀ v true w) = 1 := by
          have := congrFun (congrFun h1 (Function.update x₀ v true)) (Function.update x₀ v true)
          simpa [tensorOp_apply] using this
        have h01 : ∏ w : V, U w (x₀ w) (Function.update x₀ v true w) = 0 := by
          have hne_xy : x₀ ≠ Function.update x₀ v true := fun h => by
            have := congrFun h v; simp [x₀] at this
          have := congrFun (congrFun h1 x₀) (Function.update x₀ v true)
          simpa [tensorOp_apply, Matrix.one_apply, hne_xy] using this
        have h10 : ∏ w : V, U w (Function.update x₀ v true w) (x₀ w) = 0 := by
          have hne_xy : Function.update x₀ v true ≠ x₀ := fun h => by
            have := congrFun h v; simp [x₀] at this
          have := congrFun (congrFun h1 (Function.update x₀ v true)) x₀
          simpa [tensorOp_apply, Matrix.one_apply, hne_xy] using this
        have hsplit : ∀ a b : Bool,
            ∏ w : V, U w (Function.update x₀ v a w) (Function.update x₀ v b w) =
              U v a b * ∏ w ∈ Finset.univ.erase v, U w false false := by
          intro a b
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun w hw => ?_
          simp [Function.update_of_ne (Finset.mem_erase.mp hw).1, x₀]
        have hx0_upd : Function.update x₀ v false = x₀ := by
          funext w; by_cases hw : w = v <;> simp [x₀, hw]
        have hdiag1' :
            ∏ w : V, U w (Function.update x₀ v false w) (Function.update x₀ v false w) = 1 := by
          simpa [hx0_upd] using hdiag1
        have h01_u :
            ∏ w : V, U w (Function.update x₀ v false w) (Function.update x₀ v true w) = 0 := by
          simpa [hx0_upd] using h01
        have h10_u :
            ∏ w : V, U w (Function.update x₀ v true w) (Function.update x₀ v false w) = 0 := by
          simpa [hx0_upd] using h10
        rw [hsplit] at hdiag1' hdiag_t h01_u h10_u
        have heq_diag : U v false false = U v true true :=
          mul_right_cancel₀ hprod_rest_ne (hdiag1'.trans hdiag_t.symm)
        have h01' : U v false true = 0 := (mul_eq_zero.mp h01_u).resolve_right hprod_rest_ne
        have h10' : U v true false = 0 := (mul_eq_zero.mp h10_u).resolve_right hprod_rest_ne
        have hUv_eq : U v = U v false false • (1 : Matrix Bool Bool ℂ) := by
          ext i j; cases i <;> cases j <;> simp [heq_diag, h01', h10']
        exact isPhaseMultiple_of_mem_unitaryGroup_eq_smul_one (hUunit v) hUv_eq
      exact (mem_localSupport_iff U v).mp hvS hU_phase
    have hbound := two_mul_le_card_localSupport_of_isKPairable (graphState G) _ hpair U hUunit
      hUne hUfix
    rw [hUsupp, hDL, hLcard] at hbound
    have hceil : (localMinDegree G : ℝ) / 2 ≤ (Nat.ceil ((localMinDegree G : ℝ) / 2) : ℝ) :=
      Nat.le_ceil _
    have hboundR : 2 * ((Nat.ceil ((localMinDegree G : ℝ) / 2) : ℝ) + 1) ≤
        (localMinDegree G : ℝ) + 1 := by exact_mod_cast hbound
    linarith

/-- **Corollary 2 (`cor:vertexcover`, `main.tex:273-280`)**: A graph state `|G⟩` is not
`(⌈(τ(G) + log₂(τ(G))) / 4⌉ + 1)`-pairable. -/
theorem not_isKPairable_ceil_vertexCoverNum_add_logb_div_four_succ (G : SimpleGraph V) :
    ¬ IsKPairable (graphState G)
      (Nat.ceil (((G.vertexCoverNum.toNat : ℝ) +
        Real.logb 2 (G.vertexCoverNum.toNat : ℝ)) / 4) + 1) := by
  intro hpair
  have hle : Nat.ceil ((localMinDegree G : ℝ) / 2) ≤
      Nat.ceil (((G.vertexCoverNum.toNat : ℝ) +
        Real.logb 2 (G.vertexCoverNum.toNat : ℝ)) / 4) := by
    by_cases hτ1 : G.vertexCoverNum.toNat = 1
    · have hd1 : localMinDegree G ≤ 1 := localMinDegree_le_one_of_vertexCoverNum_eq_one G hτ1
      have hLHS : Nat.ceil ((localMinDegree G : ℝ) / 2) ≤ 1 := by
        rw [Nat.ceil_le]
        have : (localMinDegree G : ℝ) ≤ 1 := by exact_mod_cast hd1
        linarith
      have hRHS : 1 ≤ Nat.ceil (((G.vertexCoverNum.toNat : ℝ) +
          Real.logb 2 (G.vertexCoverNum.toNat : ℝ)) / 4) := by
        rw [hτ1]; norm_num
      omega
    · have hcp := two_mul_localMinDegree_le_vertexCoverNum_add_logb G hτ1
      exact Nat.ceil_mono (by linarith)
  exact not_isKPairable_ceil_localMinDegree_div_two_succ G (hpair.mono (by omega))

end UpperBounds

section CLOCCPairabilityAndUniversality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 2 (`prop:cond_k_pairaibility`, `main.tex:292-295`)**: A graph state `|G⟩` is
`k`-pairable by CLOCC protocols (`2 * k ≤ |V|`) if and only if every perfect matching on every
`2k`-vertex subset `K ⊆ V` is a vertex-minor of `G`. -/
theorem isKPairableCLOCC_iff_all_perfectMatching_vertexMinor (G : SimpleGraph V) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) :
    IsKPairableCLOCC (graphState G) k ↔
      ∀ (K : Finset V), K.card = 2 * k →
        ∀ (H : SimpleGraph K), IsPerfectMatchingGraph H → IsVertexMinorOn G K H := by
  constructor
  · intro hpair K hKcard H hH
    let π := extendByIsolated K H
    have hπ : IsMatchingGraph π k := isMatchingGraph_extendByIsolated hKcard hH
    have hclocc : CanTransformCLOCC (pureState (graphState G)) (graphState π) := hpair.2 π hπ
    obtain ⟨A, G', C, c, hiso, hvmA, hC, hcne, hEq⟩ :=
      exists_vertexMinor_branch_of_canTransformCLOCC_graphState (norm_graphState π) hclocc
    have hG'eq : G' = π :=
      eq_of_localUnitary_graphState_isMatching hπ (fun v => (hC v).mem_unitaryGroup) hcne hEq
    subst hG'eq
    have hKsubA : K ⊆ A := by
      intro u huK
      by_contra huA
      have hdeg1 : (H.neighborSet ⟨u, huK⟩).ncard = 1 := hH.neighborSet_ncard ⟨u, huK⟩
      have hne : (H.neighborSet ⟨u, huK⟩).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨w, huw⟩ := hne
      have hadj : π.Adj u w.1 := (extendByIsolated_adj K H u w.1).mpr ⟨huK, w.2, huw⟩
      exact hiso u huA w.1 hadj
    rcases (isVertexMinorOn_iff G A _).mp hvmA with ⟨G₀, hGG₀, hG₀ind⟩
    rw [isVertexMinorOn_iff]
    refine ⟨G₀, hGG₀, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have h1 : G₀.Adj x y ↔ π.Adj x y := by
      have := congrArg (fun M : SimpleGraph A => M.Adj ⟨x, hKsubA hx⟩ ⟨y, hKsubA hy⟩) hG₀ind
      exact Iff.of_eq this
    simp only [SimpleGraph.induce_adj]
    rw [h1, extendByIsolated_adj]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hx, hy, h⟩⟩
  · intro hall
    refine ⟨hk, fun π hπ => ?_⟩
    let K := matchedVertices π
    have hKcard : K.card = 2 * k := hπ.card_matchedVertices
    have hvm : IsVertexMinorOn G K (π.induce (K : Set V)) :=
      hall K hKcard _ hπ.isPerfectMatchingGraph_induce
    rw [hπ.eq_extendByIsolated]
    exact canTransformCLOCC_of_isVertexMinorOn G K _ hvm

/-- **Proposition 4 (`main.tex:470-472`)**: If `G` is `k`-vertex-minor universal, then for
every `k`-subset `K ⊆ V` and every stabilizer state `φ` on `K`, one can induce `φ` on `K` (with
`|+⟩` on `V \ K`) from `|G⟩` by a CLOCC protocol. -/
theorem canTransformCLOCC_stabilizerState_of_isVertexMinorUniversal
    (G : SimpleGraph V) (k : ℕ) (h : IsVertexMinorUniversal G k)
    (K : Finset V) (hK : K.card = k)
    (φ : EuclideanSpace ℂ (K → Bool)) (hφ : IsStabilizerState φ) :
    CanTransformCLOCC (pureState (graphState G)) (embedStateWithPlus K φ) := by
  obtain ⟨H, C, c, hc_norm, hC_cliff, hCEq⟩ :=
    exists_graphState_localClifford_of_isStabilizerState φ hφ
  have hvm : IsVertexMinorOn G K H := h.isVertexMinorOn K hK H
  have h1 : CanTransformCLOCC (pureState (graphState G)) (graphState (extendByIsolated K H)) :=
    canTransformCLOCC_of_isVertexMinorOn G K H hvm
  let C_full : V → Matrix Bool Bool ℂ := fun v => if hv : v ∈ K then C ⟨v, hv⟩ else 1
  have hC_full_cliff : ∀ v, IsSingleQubitClifford (C_full v) := fun v => by
    dsimp only [C_full]; split_ifs with hv
    · exact hC_cliff ⟨v, hv⟩
    · exact isSingleQubitClifford_one
  have hno_cross : ∀ u ∈ K, ∀ v ∉ K, ¬ (extendByIsolated K H).Adj u v := by
    intro u _ v hv hadj
    exact hv ((extendByIsolated_adj K H u v).mp hadj).2.1
  have hindK : (extendByIsolated K H).induce (K : Set V) = H := extendByIsolated_induce K H
  have hindC : (extendByIsolated K H).induce { v : V | v ∉ K } = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, bot_adj, extendByIsolated_adj, iff_false]
    rintro ⟨huK, _, _⟩
    exact hu huK
  have hmul_eq : tensorOp C_full *ᵥ (graphState (extendByIsolated K H)).ofLp =
      c • (embedStateWithPlus K φ).ofLp := by
    funext x
    simp only [Matrix.mulVec, dotProduct, tensorOp_apply, Pi.smul_apply, smul_eq_mul,
      embedStateWithPlus, WithLp.ofLp_toLp]
    rw [← Equiv.sum_comp (splitConfig K).symm, Fintype.sum_prod_type]
    have hterm : ∀ (z : K → Bool) (t : { v : V // v ∉ K } → Bool),
        (∏ v : V, C_full v (x v) ((splitConfig K).symm (z, t) v)) *
          (graphState (extendByIsolated K H)).ofLp ((splitConfig K).symm (z, t)) =
        ((∏ v : K, C v (x v.1) (z v)) * (graphState H).ofLp z) *
        ((if t = (fun v : { v : V // v ∉ K } => x v.1) then (1 : ℂ) else 0) *
          (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp t) := by
      intro z t
      let y := (splitConfig K).symm (z, t)
      have hzy : (fun v : K => y v.1) = z :=
        funext fun ⟨v, hv⟩ => splitConfig_symm_of_mem K z t hv
      have hty : (fun v : { v : V // v ∉ K } => y v.1) = t :=
        funext fun ⟨v, hv⟩ => splitConfig_symm_of_not_mem K z t hv
      rw [graphState_factor_of_no_crossing_edges (extendByIsolated K H) K hno_cross y]
      have hK1 : (graphState ((extendByIsolated K H).induce (K : Set V))).ofLp (fun v => y v.1) =
          (graphState H).ofLp z := by
        rw [hindK]; exact congrArg (graphState H).ofLp hzy
      have hC1 :
          (graphState ((extendByIsolated K H).induce { v : V | v ∉ K })).ofLp (fun v => y v.1) =
          (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp t := by
        rw [hindC]
        exact congrArg (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp hty
      rw [hK1, hC1]
      have hprod : ∏ v : V, C_full v (x v) (y v) =
          (∏ v : K, C v (x v.1) (z v)) *
            if t = (fun v : { v : V // v ∉ K } => x v.1) then (1 : ℂ) else 0 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ K)]
        congr 1
        · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩) ?_
          intro v hv
          have hvK : v ∈ K := (Finset.mem_filter.mp hv).2
          simp [C_full, hvK, y, splitConfig_symm_of_mem K z t hvK]
        · by_cases hteq : t = fun v : { v : V // v ∉ K } => x v.1
          · simp only [hteq, ↓reduceIte]
            refine Finset.prod_eq_one fun v hv => ?_
            have hvK : v ∉ K := (Finset.mem_filter.mp hv).2
            have hyv : y v = x v := by
              change (splitConfig K).symm (z, t) v = x v
              rw [splitConfig_symm_of_not_mem K z t hvK, hteq]
            simp [C_full, hvK, hyv]
          · simp only [hteq, ↓reduceIte]
            have hex : ∃ v : { v : V // v ∉ K }, t v ≠ x v.1 := by
              by_contra hall; push Not at hall; exact hteq (funext hall)
            obtain ⟨⟨v, hvK⟩, hvne⟩ := hex
            refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK⟩) ?_
            have hyv : y v = t ⟨v, hvK⟩ := splitConfig_symm_of_not_mem K z t hvK
            simp [C_full, hvK, hyv, Ne.symm hvne]
      rw [hprod]; ring
    simp_rw [hterm]
    have hsum_t : ∀ z : K → Bool,
        ∑ t : { v : V // v ∉ K } → Bool,
          ((∏ v : K, C v (x v.1) (z v)) * (graphState H).ofLp z) *
          ((if t = (fun v : { v : V // v ∉ K } => x v.1) then (1 : ℂ) else 0) *
            (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp t) =
        ((∏ v : K, C v (x v.1) (z v)) * (graphState H).ofLp z) *
          (graphState (⊥ : SimpleGraph { v : V // v ∉ K })).ofLp (fun v => x v.1) := by
      intro z
      rw [Finset.sum_eq_single (fun v : { v : V // v ∉ K } => x v.1)]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_t, ← Finset.sum_mul]
    have hCx : (∑ z : K → Bool, (∏ v : K, C v (x v.1) (z v)) * (graphState H).ofLp z) =
        c * φ.ofLp (fun v => x v.1) := by
      simpa [Matrix.mulVec, dotProduct, tensorOp_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hCEq (fun v : K => x v.1)
    rw [hCx]; ring
  exact h1.trans (canTransformCLOCC_of_localClifford hC_full_cliff hc_norm hmul_eq)

/-- **Corollary 3 (`main.tex:478-480`)** (CLOCC form): If `G` is `2k`-vertex-minor
universal, then `|G⟩` is `k`-pairable by CLOCC protocols. -/
theorem isKPairableCLOCC_of_isVertexMinorUniversal_two_mul
    (G : SimpleGraph V) (k : ℕ) (h : IsVertexMinorUniversal G (2 * k)) :
    IsKPairableCLOCC (graphState G) k :=
  (isKPairableCLOCC_iff_all_perfectMatching_vertexMinor G h.le_card).mpr
    fun K hK H _ => h.isVertexMinorOn K hK H

/-- **Corollary 3 (`main.tex:478-480`)**: If `G` is `2k`-vertex-minor universal, then `|G⟩`
is `k`-pairable. -/
theorem isKPairable_of_isVertexMinorUniversal_two_mul
    (G : SimpleGraph V) (k : ℕ) (h : IsVertexMinorUniversal G (2 * k)) :
    IsKPairable (graphState G) k :=
  (isKPairableCLOCC_of_isVertexMinorUniversal_two_mul G k h).toLOCC

end CLOCCPairabilityAndUniversality

section RobustPairability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting a trusted vertex `u ∉ M` via `Z`-measurement and trusted-party corrections preserves
the traced-out graph state `Tr_M(|G⟩⟨G|) ↦ Tr_M(|G \ u⟩⟨G \ u|)` (`main.tex:604`). -/
private theorem canTransformCLOCC_partialTraceOn_deleteVertex (G : SimpleGraph V)
    (M : Finset V) {u : V} (huM : u ∉ M) :
    ∃ P : CLOCCProtocol { v : V // v ∉ M },
      P.eval (partialTraceOn M (pureState (graphState G))) =
        partialTraceOn M (pureState (graphState (deleteVertex G u))) := by
  let u' : { v : V // v ∉ M } := ⟨u, huM⟩
  let P : CLOCCProtocol { v : V // v ∉ M } := .measure u' .Z fun b =>
    CLOCCProtocol.applyLocalClifford
      (fun v => zMeasureCorrection G u b v.1)
      (fun v => zMeasureCorrection_isClifford G u b v.1)
  refine ⟨P, ?_⟩
  rw [CLOCCProtocol.eval_measure, CLOCCProtocol.eval_applyLocalClifford,
    CLOCCProtocol.eval_applyLocalClifford]
  have hbranch : ∀ b : Bool,
      tensorOp (fun v : { v : V // v ∉ M } => zMeasureCorrection G u b v.1) *
        (localOp u' (PauliAxis.Z.proj b) * partialTraceOn M (pureState (graphState G)) *
          (localOp u' (PauliAxis.Z.proj b))ᴴ) *
        (tensorOp (fun v : { v : V // v ∉ M } => zMeasureCorrection G u b v.1))ᴴ =
      ((2 : ℂ)⁻¹) • partialTraceOn M (pureState (graphState (deleteVertex G u))) := by
    intro b
    have hE_pull : localOp u' (PauliAxis.Z.proj b) * partialTraceOn M (pureState (graphState G)) *
          (localOp u' (PauliAxis.Z.proj b))ᴴ =
        partialTraceOn M (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
          (localOp u (PauliAxis.Z.proj b))ᴴ) := by
      let E : V → Matrix Bool Bool ℂ := Function.update (fun _ => 1) u (PauliAxis.Z.proj b)
      have hEM : ∀ v ∈ M, E v ∈ unitaryGroup Bool ℂ := fun v hv => by
        have hvu : v ≠ u := fun h => huM (h ▸ hv)
        simp [E, hvu]
      have hpull := partialTraceOn_conj_tensorOp M E hEM (pureState (graphState G))
      have hE_eq : (fun v : { v : V // v ∉ M } => E v.1) =
          Function.update (fun _ => 1) u' (PauliAxis.Z.proj b) := by
        funext v
        by_cases hvu : v = u'
        · subst hvu; simp [E, u']
        · have hvne : v.1 ≠ u := fun h => hvu (Subtype.ext h)
          simp [E, hvu, hvne]
      rw [localOp_eq_tensorOp, localOp_eq_tensorOp, ← hE_eq]
      exact hpull.symm
    rw [hE_pull]
    have hZ_pull := partialTraceOn_conj_tensorOp M (zMeasureCorrection G u b)
      (fun v _ => (zMeasureCorrection_isClifford G u b v).mem_unitaryGroup)
      (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
        (localOp u (PauliAxis.Z.proj b))ᴴ)
    rw [← hZ_pull]
    have hinner : tensorOp (zMeasureCorrection G u b) *
        (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
          (localOp u (PauliAxis.Z.proj b))ᴴ) *
        (tensorOp (zMeasureCorrection G u b))ᴴ =
        ((2 : ℂ)⁻¹) • pureState (graphState (deleteVertex G u)) := by
      have h1 : tensorOp (zMeasureCorrection G u b) *
          (localOp u (PauliAxis.Z.proj b) * pureState (graphState G) *
            (localOp u (PauliAxis.Z.proj b))ᴴ) *
          (tensorOp (zMeasureCorrection G u b))ᴴ =
        (tensorOp (zMeasureCorrection G u b) * localOp u (PauliAxis.Z.proj b)) *
          pureState (graphState G) *
          (tensorOp (zMeasureCorrection G u b) * localOp u (PauliAxis.Z.proj b))ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [h1, mul_pureState_mul_conjTranspose, ← Matrix.mulVec_mulVec, zMeasure_mulVec_graphState]
      ext x y
      simp only [Cslib.Quantum.pureState_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, star_mul]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      linear_combination (graphState (deleteVertex G u)).ofLp x *
        star ((graphState (deleteVertex G u)).ofLp y) * hsq
    rw [hinner]
    ext x y
    simp only [partialTraceOn_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hbranch false, hbranch true, ← add_smul]
  norm_num

/-- **Proposition 8 (`main.tex:591-605`)**: If `G` is `k`-vertex-minor universal and
`2 * k' ≤ k`, then `|G⟩` is a `(k - 2 * k')`-robust `k'`-pairable state. -/
theorem isRobustKPairable_of_isVertexMinorUniversal (G : SimpleGraph V) (k k' : ℕ)
    (h : IsVertexMinorUniversal G k) (hk' : 2 * k' ≤ k) :
    IsRobustKPairable (graphState G) (k - 2 * k') k' := by
  refine ⟨isKPairable_of_isVertexMinorUniversal_two_mul G k' (h.mono hk'), fun M hM π hπ => ?_⟩
  let K_sub : Finset { v : V // v ∉ M } := matchedVertices π
  have hKsub_card : K_sub.card = 2 * k' := hπ.card_matchedVertices
  let K : Finset V := K_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hKcard : K.card = 2 * k' := by rw [Finset.card_map, hKsub_card]
  have hdisj : Disjoint K M := by
    rw [Finset.disjoint_left]
    intro v hvK hvM
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hvK
    exact w.2 hvM
  let KM : Finset V := K ∪ M
  have hKMcard : KM.card ≤ k := by
    rw [Finset.card_union_of_disjoint hdisj, hKcard]; omega
  -- Define `τ` on `K ∪ M`: edges of `π` on `K`, and all vertices of `M` isolated.
  let τ : SimpleGraph KM := {
    Adj := fun u v => ∃ (hu : u.1 ∉ M) (hv : v.1 ∉ M), π.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
    symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, (π.adj_comm _ _).mp hadj⟩⟩
    loopless := ⟨fun _ ⟨hu, _, hadj⟩ => π.loopless.irrefl ⟨_, hu⟩ hadj⟩
  }
  have hvm : IsVertexMinorOn G KM τ := (h.mono hKMcard).isVertexMinorOn KM rfl τ
  rcases (isVertexMinorOn_iff G KM τ).mp hvm with ⟨G', hGG', hG'ind⟩
  obtain ⟨U, hUcliff, hUG⟩ := exists_localClifford_mulVec_graphState_of_lcEquiv hGG'
  -- Step 1: Trusted parties apply `U|_{V \ M}`, transforming `Tr_M(|G⟩⟨G|)` to `Tr_M(|G'⟩⟨G'|)`.
  let P_lc : CLOCCProtocol { v : V // v ∉ M } :=
    CLOCCProtocol.applyLocalClifford (fun v => U v.1) (fun v => hUcliff v.1)
  have hP_lc : P_lc.eval (partialTraceOn M (pureState (graphState G))) =
      partialTraceOn M (pureState (graphState G')) := by
    rw [CLOCCProtocol.eval_applyLocalClifford,
      ← partialTraceOn_conj_tensorOp M U (fun v _ => (hUcliff v).mem_unitaryGroup),
      mul_pureState_mul_conjTranspose, hUG]
  -- Step 2: Trusted parties `Z`-delete all vertices `R = V \ (K ∪ M) ⊆ V \ M`.
  let R : List V := (Finset.univ \ KM).toList
  have hR_notM : ∀ u ∈ R, u ∉ M := fun u hu => by
    have hnotKM : u ∉ KM := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)).2
    exact fun huM => hnotKM (Finset.mem_union_right K huM)
  have hdel_list : ∀ (l : List V), (∀ u ∈ l, u ∉ M) → ∀ (G₀ : SimpleGraph V),
      ∃ P : CLOCCProtocol { v : V // v ∉ M },
        P.eval (partialTraceOn M (pureState (graphState G₀))) =
          partialTraceOn M (pureState (graphState (deleteVertices G₀ l))) := by
    intro l
    induction l with
    | nil =>
      intro _ G₀
      exact ⟨.done, by rw [CLOCCProtocol.eval_done, deleteVertices_nil]⟩
    | cons u t ih =>
      intro hl G₀
      obtain ⟨P₁, hP₁⟩ := canTransformCLOCC_partialTraceOn_deleteVertex G₀ M
        (hl u (List.mem_cons_self ..))
      obtain ⟨P₂, hP₂⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem u hw)) (deleteVertex G₀ u)
      exact ⟨P₁.seq P₂, by rw [CLOCCProtocol.eval_seq, hP₁, hP₂, deleteVertices_cons]⟩
  obtain ⟨P_del, hP_del⟩ := hdel_list R hR_notM G'
  -- Step 3: In `G'' = deleteVertices G' R`, `M` is isolated and `G''[V \ M] = π`, so
  -- `Tr_M(|G''⟩⟨G''|) = pureState |π⟩`!
  let G'' := deleteVertices G' R
  have hno_cross : ∀ u ∈ M, ∀ v ∉ M, ¬ G''.Adj u v := by
    intro u huM v hvM huv
    rw [deleteVertices_adj] at huv
    have huKM : u ∈ KM := Finset.mem_union_right K huM
    have hvKM : v ∈ KM := by
      have hvnotR : v ∉ R := huv.2.1
      simp only [R, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and,
        not_not] at hvnotR
      exact hvnotR
    have hτadj : τ.Adj ⟨u, huKM⟩ ⟨v, hvKM⟩ := by
      rw [← hG'ind]; exact huv.2.2
    exact hτadj.choose huM
  have hind_rest : G''.induce { v : V | v ∉ M } = π := by
    ext ⟨u, huM⟩ ⟨v, hvM⟩
    simp only [SimpleGraph.induce_adj, G'', deleteVertices_adj, R, Finset.mem_toList,
      Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    constructor
    · rintro ⟨huKM, hvKM, huv⟩
      have hτadj : τ.Adj ⟨u, huKM⟩ ⟨v, hvKM⟩ := by rw [← hG'ind]; exact huv
      exact hτadj.choose_spec.choose_spec
    · intro huv
      have huK : u ∈ K := Finset.mem_map.mpr ⟨⟨u, huM⟩,
        (hπ.mem_matchedVertices_iff ⟨u, huM⟩).mpr ⟨⟨v, hvM⟩, huv⟩, rfl⟩
      have hvK : v ∈ K := Finset.mem_map.mpr ⟨⟨v, hvM⟩,
        (hπ.mem_matchedVertices_iff ⟨v, hvM⟩).mpr ⟨⟨u, huM⟩, (π.adj_comm _ _).mp huv⟩, rfl⟩
      have huKM : u ∈ KM := Finset.mem_union_left M huK
      have hvKM : v ∈ KM := Finset.mem_union_left M hvK
      refine ⟨huKM, hvKM, ?_⟩
      have hτadj : τ.Adj ⟨u, huKM⟩ ⟨v, hvKM⟩ := ⟨huM, hvM, huv⟩
      rw [← hG'ind] at hτadj
      exact hτadj
  have htrace_eq : partialTraceOn M (pureState (graphState G'')) = pureState (graphState π) := by
    refine partialTraceOn_pureState_tensor M (graphState G'')
      (graphState (G''.induce (M : Set V))) (graphState π) (norm_graphState _) fun ⟨z, t⟩ => ?_
    rw [graphState_factor_of_no_crossing_edges G'' M hno_cross, hind_rest]
    exact congrArg₂ (· * ·)
      (congrArg (graphState (G''.induce (M : Set V))).ofLp
        (funext fun ⟨v, hv⟩ => splitConfig_symm_of_mem M z t hv))
      (congrArg (graphState π).ofLp
        (funext fun ⟨v, hv⟩ => splitConfig_symm_of_not_mem M z t hv))
  exact CanTransformLOCC.mk (P_lc.seq P_del).toLOCC (by
    rw [CLOCCProtocol.eval_toLOCC, CLOCCProtocol.eval_seq, hP_lc, hP_del, htrace_eq])

end RobustPairability

section ConnectivityAndExamples

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem walk_jump_of_adj_support_tail {H : SimpleGraph V} {w c b : V}
    (s : H.Walk c b) (h : ∃ x ∈ s.support.tail, H.Adj w x) :
    ∃ q' : H.Walk w b, q'.length < s.length + 1 := by
  induction s with
  | nil => obtain ⟨_, hx, _⟩ := h; cases hx
  | @cons c₁ c₂ _ _ s' ihs =>
    obtain ⟨x, hx, hwx⟩ := h
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
    cases s' with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨.cons hwx .nil, by simp⟩
    | cons hde s'' =>
      rw [SimpleGraph.Walk.support_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨.cons hwx (.cons hde s''), by simp⟩
      · obtain ⟨q', hq'⟩ := ihs ⟨x, by
          rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact hx', hwx⟩
        exact ⟨q', by simp at hq' ⊢; omega⟩

omit [Fintype V] [DecidableEq V] in
private theorem walk_lift_localComplement {H : SimpleGraph V} {w c b : V}
    (s : H.Walk c b) (hno : ∀ x ∈ s.support.tail, ¬ H.Adj w x) :
    ∃ s' : (localComplement H w).Walk c b, s'.length = s.length := by
  induction s with
  | nil => exact ⟨.nil, rfl⟩
  | @cons c₁ c₂ _ hc₁₂ s' ihs =>
    have hc₂ : ¬ H.Adj w c₂ := hno c₂ (by
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.start_mem_support s')
    have hc₁₂' : (localComplement H w).Adj c₁ c₂ := by
      rw [localComplement_adj]
      exact ⟨H.ne_of_adj hc₁₂, by simp [hc₁₂, hc₂]⟩
    have hno' : ∀ x ∈ s'.support.tail, ¬ H.Adj w x := fun x hx =>
      hno x (by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail hx)
    obtain ⟨s'', hs''⟩ := ihs hno'
    exact ⟨.cons hc₁₂' s'', by simp [hs'']⟩

omit [Fintype V] in
/-- Contracting an induced path in `G` via local complementations yields an edge `{u, v}` as a
vertex-minor whenever `G.Reachable u v` (`u ≠ v`). -/
private theorem isVertexMinorOn_edge_of_reachable (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hreach : G.Reachable u v) :
    IsVertexMinorOn G {u, v} (⊤ : SimpleGraph ({u, v} : Finset V)) := by
  have hwalk : ∀ (n : ℕ) (H : SimpleGraph V) (a b : V), a ≠ b →
      ∀ (p : H.Walk a b), p.length = n →
        IsVertexMinorOn H {a, b} (⊤ : SimpleGraph ({a, b} : Finset V)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H a b hab p hlen
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ w _ haw q =>
        by_cases hwb : w = b
        · subst hwb
          rw [isVertexMinorOn_iff]
          refine ⟨H, .refl H, ?_⟩
          ext ⟨x, hx⟩ ⟨y, hy⟩
          simp only [SimpleGraph.induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · simp
          · rw [Finset.mem_singleton.mp hy']; simp [hab, haw]
          · rw [Finset.mem_singleton.mp hx']; simp [hab.symm, (H.adj_comm _ _).mp haw]
          · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']; simp
        · by_cases hab_adj : H.Adj a b
          · exact ih 1 (by
              simp only [SimpleGraph.Walk.length_cons] at hlen
              cases q with
              | nil => exact absurd rfl hwb
              | cons _ _ => simp at hlen; omega) H a b hab (.cons hab_adj .nil) rfl
          · cases q with
            | nil => exact absurd rfl hwb
            | @cons _ z _ hwz r =>
              by_cases haz : H.Adj a z
              · have hshort : (SimpleGraph.Walk.cons haz r).length < n := by
                  simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
                exact ih _ hshort H a b hab (.cons haz r) rfl
              · by_cases haz_eq : a = z
                · subst haz_eq
                  have hshort : r.length < n := by
                    simp only [SimpleGraph.Walk.length_cons] at hlen; omega
                  exact ih _ hshort H a b hab r rfl
                · let H' := localComplement H w
                  have haz' : H'.Adj a z := by
                    rw [localComplement_adj]
                    exact ⟨haz_eq, by simp [haz, (H.adj_comm _ _).mp haw, hwz]⟩
                  by_cases hrev : ∃ x ∈ r.support.tail, H.Adj w x
                  · obtain ⟨q', hq'⟩ := walk_jump_of_adj_support_tail r hrev
                    have hshort : (SimpleGraph.Walk.cons haw q').length < n := by
                      simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
                    exact ih _ hshort H a b hab (.cons haw q') rfl
                  · push Not at hrev
                    obtain ⟨r', hr'⟩ := walk_lift_localComplement r hrev
                    have hshort : (SimpleGraph.Walk.cons haz' r').length < n := by
                      simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
                    have hvm' := ih _ hshort H' a b hab (.cons haz' r') rfl
                    rcases (isVertexMinorOn_iff H' {a, b} _).mp hvm' with ⟨G', hH'G', hG'ind⟩
                    exact (isVertexMinorOn_iff H {a, b} _).mpr
                      ⟨G', (IsLCEquiv.step H w).trans hH'G', hG'ind⟩
  obtain ⟨p⟩ := hreach
  exact hwalk p.length G u v hne p rfl

/-- **Section 2 inline characterization (`main.tex:136`)**: For `2 ≤ |V|`, a graph state `|G⟩` is
`1`-pairable if and only if `G` is connected (and equivalently `1`-pairable by CLOCC). -/
theorem isKPairable_one_iff_connected (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    IsKPairable (graphState G) 1 ↔ G.Connected := by
  constructor
  · intro hpair
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    let A : Finset V := Finset.univ.filter fun w => G.Reachable u w
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvA : v ∉ A := fun hv => hnr (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := fun h => hvA (h ▸ huA)
    have hno_cross : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b := fun a ha b hb hab =>
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        (Finset.mem_filter.mp ha).2.trans hab.reachable⟩)
    let π := extendByIsolated {u, v} (⊤ : SimpleGraph ({u, v} : Finset V))
    have hperf : IsPerfectMatchingGraph (⊤ : SimpleGraph ({u, v} : Finset V)) := by
      refine IsPerfectMatchingGraph.mk fun ⟨w, hw⟩ => ?_
      rcases Finset.mem_insert.mp hw with hw_eq | hw'
      · have hwu : (⟨w, hw⟩ : ({u, v} : Finset V)) = ⟨u, Finset.mem_insert_self u {v}⟩ :=
          Subtype.ext hw_eq
        rw [hwu]
        have hset : (⊤ : SimpleGraph ({u, v} : Finset V)).neighborSet
            ⟨u, Finset.mem_insert_self u {v}⟩ =
            {⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩} := by
          ext ⟨z, hz⟩
          rcases Finset.mem_insert.mp hz with hz_eq | hz'
          · subst hz_eq; simp [huv]
          · have hzv := Finset.mem_singleton.mp hz'; subst hzv; simp [huv.symm]
        rw [hset, Set.ncard_singleton]
      · have hwv : (⟨w, hw⟩ : ({u, v} : Finset V)) =
            ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ :=
          Subtype.ext (Finset.mem_singleton.mp hw')
        rw [hwv]
        have hset : (⊤ : SimpleGraph ({u, v} : Finset V)).neighborSet
            ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ =
            {⟨u, Finset.mem_insert_self u {v}⟩} := by
          ext ⟨z, hz⟩
          rcases Finset.mem_insert.mp hz with hz_eq | hz'
          · subst hz_eq; simp [huv]
          · have hzv := Finset.mem_singleton.mp hz'; subst hzv; simp [huv.symm]
        rw [hset, Set.ncard_singleton]
    have hπ : IsMatchingGraph π 1 :=
      isMatchingGraph_extendByIsolated (Finset.card_pair huv) hperf
    obtain ⟨P, hP⟩ := (hpair.2 π hπ).exists_protocol
    obtain ⟨M, c, hcne, hM⟩ := P.exists_product_kraus_mulVec_eq_smul (norm_graphState π) hP
    let M_A : Matrix (A → Bool) (A → Bool) ℂ := tensorOp (fun w : A => M w.1)
    let M_C : Matrix ({ w : V // w ∉ A } → Bool) ({ w : V // w ∉ A } → Bool) ℂ :=
      tensorOp (fun w : { w : V // w ∉ A } => M w.1)
    let φ₁ : (A → Bool) → ℂ := M_A *ᵥ (graphState (G.induce (A : Set V))).ofLp
    let φ₂ : ({ w : V // w ∉ A } → Bool) → ℂ :=
      M_C *ᵥ (graphState (G.induce { w : V | w ∉ A })).ofLp
    have hfac : ∀ x : V → Bool, c * (graphState π).ofLp x =
        φ₁ (fun w => x w.1) * φ₂ (fun w => x w.1) := by
      intro x
      have hx := congrFun hM x
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      simp only [Matrix.mulVec, dotProduct, tensorOp_apply, φ₁, φ₂, M_A, M_C]
      rw [← Equiv.sum_comp (splitConfig A).symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      let y := (splitConfig A).symm (z, t)
      have hzy : (fun w : A => y w.1) = z :=
        funext fun ⟨w, hw⟩ => splitConfig_symm_of_mem A z t hw
      have hty : (fun w : { w : V // w ∉ A } => y w.1) = t :=
        funext fun ⟨w, hw⟩ => splitConfig_symm_of_not_mem A z t hw
      have hprod : ∏ w : V, M w (x w) (y w) =
          (∏ w : A, M w.1 (x w.1) (z w)) * (∏ w : { w : V // w ∉ A }, M w.1 (x w.1) (t w)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
        congr 1
        · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩) ?_
          intro w hw
          simp [y, splitConfig_symm_of_mem A z t (Finset.mem_filter.mp hw).2]
        · refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩) ?_
          intro w hw
          simp [y, splitConfig_symm_of_not_mem A z t (Finset.mem_filter.mp hw).2]
      change (∏ w : V, M w (x w) (y w)) * (graphState G).ofLp y = _
      rw [graphState_factor_of_no_crossing_edges G A hno_cross y]
      have hG1 : (graphState (G.induce (A : Set V))).ofLp (fun w => y w.1) =
          (graphState (G.induce (A : Set V))).ofLp z := congrArg (graphState _).ofLp hzy
      have hG2 : (graphState (G.induce { w : V | w ∉ A })).ofLp (fun w => y w.1) =
          (graphState (G.induce { w : V | w ∉ A })).ofLp t := congrArg (graphState _).ofLp hty
      rw [hG1, hG2, hprod]
      ring
    have huvπ : π.Adj u v := (extendByIsolated_adj _ _ u v).mpr
      ⟨Finset.mem_insert_self u {v}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v),
        by simp [huv]⟩
    exact not_factor_graphState_of_crossing_edge π A huvπ huA hvA hcne φ₁ φ₂ hfac
  · intro hconn
    have hclocc : IsKPairableCLOCC (graphState G) 1 := by
      rw [isKPairableCLOCC_iff_all_perfectMatching_vertexMinor G hcard]
      intro K hK H hH
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hK
      have hHtop : H = ⊤ := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [top_adj, ne_eq, Subtype.mk.injEq]
        have hdeg : ∀ w : ({u, v} : Finset V), (H.neighborSet w).ncard = 1 := hH.neighborSet_ncard
        constructor
        · exact fun hadj => fun hEq => H.loopless.irrefl ⟨x, hx⟩ (by
            have : (⟨x, hx⟩ : ({u, v} : Finset V)) = ⟨y, hy⟩ := Subtype.ext hEq
            rwa [← this] at hadj)
        · intro hxy
          obtain ⟨z, hxz⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg ⟨x, hx⟩]; omega)
          have hzx : z.1 ≠ x := fun h => H.loopless.irrefl ⟨x, hx⟩ (by
            have : z = ⟨x, hx⟩ := Subtype.ext h; rwa [this] at hxz)
          have hzy : z = ⟨y, hy⟩ := by
            apply Subtype.ext
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy' <;>
              rcases Finset.mem_insert.mp z.2 with hz | hz'
            · exact absurd rfl hxy
            · exact absurd rfl hxy
            · exact absurd hz hzx
            · exact (Finset.mem_singleton.mp hz').trans (Finset.mem_singleton.mp hy').symm
            · exact hz
            · exact absurd (Finset.mem_singleton.mp hz')
                (by rw [Finset.mem_singleton.mp hx'] at hzx; exact hzx)
            · exact absurd ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm)
                hxy
            · exact absurd ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm)
                hxy
          exact hzy ▸ hxz
      rw [hHtop]
      exact isVertexMinorOn_edge_of_reachable G huv (hconn.preconnected u v)
    exact hclocc.toLOCC

/-- **Section 5 counterexample (`main.tex:474`)**: Although `K₂` is not `2`-vertex-minor universal
(`not_isVertexMinorUniversal_k2_two`), `|K₂⟩` can be transformed into `|⊥⟩` (two separable qubits)
by a CLOCC protocol. -/
theorem canTransformCLOCC_k2_to_bot :
    CanTransformCLOCC (pureState (graphState (⊤ : SimpleGraph (Fin 2))))
      (graphState (⊥ : SimpleGraph (Fin 2))) := by
  have hdel : deleteVertex (⊤ : SimpleGraph (Fin 2)) 0 = ⊥ := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [deleteVertex_adj]
  rw [← hdel]
  exact canTransformCLOCC_deleteVertex (⊤ : SimpleGraph (Fin 2)) 0

/-- **Non-vacuity witness**: `|K₂⟩` is `1`-pairable (Table 1, `main.tex:538`), and `|K₃⟩` is
`1`-pairable and `2`-robust `0`-pairable / `0`-robust `1`-pairable (`main.tex:539, 592`). -/
theorem isKPairable_k2_one : IsKPairable (graphState (⊤ : SimpleGraph (Fin 2))) 1 := by
  rw [isKPairable_one_iff_connected _ (by decide)]
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact .refl u
  · exact SimpleGraph.Adj.reachable h

theorem isKPairable_k3_one : IsKPairable (graphState (⊤ : SimpleGraph (Fin 3))) 1 :=
  isKPairable_of_isVertexMinorUniversal_two_mul _ 1 isVertexMinorUniversal_k3_two

theorem isRobustKPairable_k3_zero_one :
    IsRobustKPairable (graphState (⊤ : SimpleGraph (Fin 3))) 0 1 := by
  simpa using isRobustKPairable_of_isVertexMinorUniversal (⊤ : SimpleGraph (Fin 3)) 2 1
    isVertexMinorUniversal_k3_two (by decide)

end ConnectivityAndExamples

end Papers.arxiv_2309_09956
