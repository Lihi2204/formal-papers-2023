module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.BaseTree
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Amplified Repeated Tree `T` (`arXiv:2304.02781`, Section 4)

Constructs the `K`-fold repeated decision tree `T` (`buildRepeatTree`) over `K` disjoint blocks
of variables and proves Hoeffding completeness (`evalProb_buildRepeatTree_completeness`) and
soundness (`evalProb_buildRepeatTree_soundness`).

## Main definitions

* `repeatCopies`, `repeatThresh`, `shiftTree`, `repeatTreeAux`, `buildRepeatTree`.

## Main results

* `evalProb_repeatTreeAux_eq_bernoulli`.
* `evalProb_buildRepeatTree_completeness`, `evalProb_buildRepeatTree_soundness`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Probability

/-! ### Part 5: Gap-amplified repeated tree `T` and Hoeffding bounds (`main.tex:202-212`) -/

/-- Number of independent copies `K = C * paramL φ`. -/
@[expose] def repeatCopies (C : ℕ) (φ : OneInEKHS) : ℕ := C * paramL φ

/-- Integer acceptance threshold `thresh = (7 * K) / 8 - K / (256 * (Nat.sqrt l + 1))`. -/
@[expose] def repeatThresh (C : ℕ) (φ : OneInEKHS) : ℕ :=
  let l := paramL φ
  let K := C * l
  (7 * K) / 8 - K / (256 * (Nat.sqrt l + 1))

/-- Shift every variable index in a `DecisionTree ℕ Bool` by `+ offset`. -/
@[expose] def shiftTree (offset : ℕ) : DecisionTree ℕ Bool → DecisionTree ℕ Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node (i + offset) (shiftTree offset t₀) (shiftTree offset t₁)

@[simp]
theorem shiftTree_leaf (offset : ℕ) (b : Bool) :
    shiftTree offset (.leaf b) = .leaf b := rfl

@[simp]
theorem shiftTree_node (offset i : ℕ) (t₀ t₁ : DecisionTree ℕ Bool) :
    shiftTree offset (.node i t₀ t₁) =
      .node (i + offset) (shiftTree offset t₀) (shiftTree offset t₁) := rfl

/-- `K`-fold repeated decision tree over `K * B` variables: runs `t` on blocks `0..K-1` of width
`B`, counting `1`-outputs in `ones`, and accepts iff `thresh ≤ ones`. -/
@[expose] def repeatTreeAux (t : DecisionTree ℕ Bool) (B K thresh : ℕ) :
    ℕ → ℕ → DecisionTree ℕ Bool
  | 0, ones => .leaf (decide (thresh ≤ ones))
  | rem + 1, ones =>
      let j := K - (rem + 1)
      dtBind (shiftTree (j * B) t) fun b =>
        repeatTreeAux t B K thresh rem (if b then ones + 1 else ones)

@[simp]
theorem repeatTreeAux_zero (t : DecisionTree ℕ Bool) (B K thresh ones : ℕ) :
    repeatTreeAux t B K thresh 0 ones = .leaf (decide (thresh ≤ ones)) := rfl

@[simp]
theorem repeatTreeAux_succ (t : DecisionTree ℕ Bool) (B K thresh rem ones : ℕ) :
    repeatTreeAux t B K thresh (rem + 1) ones =
      dtBind (shiftTree ((K - (rem + 1)) * B) t) fun b =>
        repeatTreeAux t B K thresh rem (if b then ones + 1 else ones) := rfl

/-- The gap-amplified decision tree `T` (`main.tex:202-212`) for constant `C` and instance `φ`. -/
@[expose] def buildRepeatTree (C : ℕ) (φ : OneInEKHS) : FinDecisionTree :=
  let L := buildL φ
  let K := repeatCopies C φ
  let thresh := repeatThresh C φ
  let rawL := buildLTreeAux φ (numVarsOf φ) (paramL φ) (2 * paramL φ + 1) 0 false 0
  ⟨K * L.numVars, toFinTree (K * L.numVars) (repeatTreeAux rawL L.numVars K thresh K 0)⟩

/-- Helper: `queriesSet (shiftTree off t)` consists of `i + off` for `i ∈ queriesSet t`. -/
theorem mem_queriesSet_shiftTree {off : ℕ} {t : DecisionTree ℕ Bool} {v : ℕ} :
    v ∈ queriesSet (shiftTree off t) ↔ ∃ i ∈ queriesSet t, v = i + off := by
  induction t with
  | leaf b => simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [shiftTree_node, queriesSet_node, Finset.mem_insert, Finset.mem_union, ih₀, ih₁]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨j, Or.inr (Or.inl hj), rfl⟩
      · exact ⟨j, Or.inr (Or.inr hj), rfl⟩
    · rintro ⟨j, rfl | hj | hj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)

/-- Bernoulli distribution on `Bool` with `true`-probability `p ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      simp
    exact hsum ▸ hasSum_fintype _⟩

private theorem bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

private theorem bernoulliPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (1 - p)).toReal = 1 - p
  exact ENNReal.toReal_ofReal (by linarith)

/-- `toFinTree` distributes over `dtBind` when every query of `t` is `< N`. -/
theorem toFinTree_dtBind {N : ℕ} (t : DecisionTree ℕ Bool) (g : Bool → DecisionTree ℕ Bool)
    (hlt : ∀ v ∈ queriesSet t, v < N) :
    toFinTree N (dtBind t g) = dtBind (toFinTree N t) (fun b => toFinTree N (g b)) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : i < N := hlt i (by simp)
    simp only [dtBind_node, toFinTree_node, hi, ↓reduceDIte,
      ih₀ (fun w hw => hlt w (by simp [hw])),
      ih₁ (fun w hw => hlt w (by simp [hw]))]

/-- `evalProb` of `toFinTree (K * B) (shiftTree (j * B) t)` equals `evalProb (toFinTree B t)` on
the `j`-th block of `Y`. -/
private theorem evalProb_shiftTree_block {B K j : ℕ} (hj : j < K)
    (t : DecisionTree ℕ Bool) (hlt : ∀ v ∈ queriesSet t, v < B)
    (Y : PartialAssignment (Fin (K * B))) :
    evalProb (toFinTree (K * B) (shiftTree (j * B) t)) Y =
      evalProb (toFinTree B t) (fun i : Fin B => Y ⟨i.val + j * B, by nlinarith [i.isLt]⟩) := by
  classical
  -- Both equal `evalProb` via `completionPMF`, or directly by read-once induction?
  -- Wait: `t` doesn't even need to be read-once — prove directly by counting completions!
  -- Actually `Y` splits into coordinates in block `j` (`i + j * B`) and coordinates outside block
  -- `j`.
  -- Let `Y_j i := Y ⟨i + j * B, _⟩`.
  let Yj : PartialAssignment (Fin B) := fun i => Y ⟨i.val + j * B, by nlinarith [i.isLt]⟩
  -- For any `x ∈ completions Y`, restricting to block `j` gives `x_j ∈ completions Yj` with same
  -- `eval`!
  have heval : ∀ x : Fin (K * B) → Bool,
      (toFinTree (K * B) (shiftTree (j * B) t)).eval x =
      (toFinTree B t).eval (fun i : Fin B => x ⟨i.val + j * B, by nlinarith [i.isLt]⟩) := by
    intro x
    clear Y Yj
    induction t with
    | leaf b => rfl
    | node v t₀ t₁ ih₀ ih₁ =>
      have hv : v < B := hlt v (by simp)
      have hvK : v + j * B < K * B := by nlinarith
      simp only [shiftTree_node, toFinTree_node, hv, hvK, ↓reduceDIte, DecisionTree.eval]
      cases x ⟨v + j * B, hvK⟩
      · exact ih₀ (fun w hw => hlt w (by simp [hw]))
      · exact ih₁ (fun w hw => hlt w (by simp [hw]))
  -- Split `Fin (K * B)` into block `j` (`B` coords) and outside block `j` (`K * B - B` coords)
  let inBlock (i : Fin (K * B)) : Prop := j * B ≤ i.val ∧ i.val < (j + 1) * B
  let freeOut := Finset.univ.filter fun i : Fin (K * B) => ¬inBlock i ∧ Y i = none
  -- Completions of `Y` biject with `completions Yj × (↥freeOut → Bool)`
  let toPair (x : Fin (K * B) → Bool) : (Fin B → Bool) × (↥freeOut → Bool) :=
    (fun i => x ⟨i.val + j * B, by nlinarith [i.isLt]⟩, fun k => x k.1)
  let ofPair (p : (Fin B → Bool) × (↥freeOut → Bool)) : Fin (K * B) → Bool := fun i =>
    if h : inBlock i then
      p.1 ⟨i.val - j * B, by have := h.1; have := h.2; rw [Nat.succ_mul] at *; omega⟩
    else if h' : Y i = none then p.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩⟩
    else (Y i).getD false
  have hof_mem : ∀ p, p.1 ∈ completions Yj → ofPair p ∈ completions Y := by
    intro ⟨u, f⟩ hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i b hi => ?_⟩
    dsimp only [ofPair]
    split_ifs with h1 h2
    · have hlt' : i.val - j * B < B := by
        have := h1.1; have := h1.2; rw [Nat.succ_mul] at *; omega
      have hcons := (Finset.mem_filter.1 hu).2 ⟨i.val - j * B, hlt'⟩ b
      have heq : (⟨(i.val - j * B) + j * B, by nlinarith⟩ : Fin (K * B)) = i :=
        Fin.ext (by simp; omega)
      exact hcons (by simpa [Yj, heq] using hi)
    · rw [hi] at h2; cases h2
    · simp [hi]
  have hto_mem : ∀ x ∈ completions Y, (toPair x).1 ∈ completions Yj := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i b hi =>
      (Finset.mem_filter.1 hx).2 ⟨i.val + j * B, by nlinarith [i.isLt]⟩ b hi⟩
  have hleft : ∀ x ∈ completions Y, ofPair (toPair x) = x := fun x hx => by
    funext i
    dsimp only [ofPair, toPair]
    split_ifs with h1 h2
    · congr 1; exact Fin.ext (by simp; omega)
    · rfl
    · cases hy : Y i with
      | none => exact absurd hy h2
      | some b => simpa using ((Finset.mem_filter.1 hx).2 i b hy).symm
  have hright : ∀ u f, toPair (ofPair (u, f)) = (u, f) := fun u f => by
    apply Prod.ext
    · funext i
      have hin : inBlock ⟨i.val + j * B, by nlinarith [i.isLt]⟩ :=
        ⟨by dsimp; omega, by dsimp; rw [Nat.succ_mul]; omega⟩
      simp only [toPair, ofPair, hin, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    · funext ⟨i, hi⟩
      obtain ⟨hnot, hnone⟩ := (Finset.mem_filter.1 hi).2
      simp [toPair, ofPair, hnot, hnone]
  have hcard_tot : (completions Y).card = (completions Yj).card * Fintype.card (↥freeOut →
    Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => toPair x) (fun x hx => Finset.mem_product.2 ⟨hto_mem x hx,
      Finset.mem_univ _⟩)
      (fun x₁ hx₁ x₂ hx₂ h => by rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, h])
      (fun ⟨u, f⟩ huf => ⟨ofPair (u, f), hof_mem (u, f) (Finset.mem_product.1 huf).1, hright u f⟩)
  have hcard_good : ((completions Y).filter fun x =>
        (toFinTree (K * B) (shiftTree (j * B) t)).eval x = true).card =
      ((completions Yj).filter fun u => (toFinTree B t).eval u = true).card *
        Fintype.card (↥freeOut → Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => toPair x)
      (fun x hx => by
        obtain ⟨hxY, hxe⟩ := Finset.mem_filter.1 hx
        rw [heval] at hxe
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hto_mem x hxY, hxe⟩, Finset.mem_univ _⟩)
      (fun x₁ hx₁ x₂ hx₂ h => by
        rw [← hleft x₁ (Finset.mem_filter.1 hx₁).1, ← hleft x₂ (Finset.mem_filter.1 hx₂).1, h])
      (fun ⟨u, f⟩ huf => by
        obtain ⟨hu, _⟩ := Finset.mem_product.1 huf
        obtain ⟨huY, hue⟩ := Finset.mem_filter.1 hu
        refine ⟨ofPair (u, f), Finset.mem_filter.2 ⟨hof_mem (u, f) huY, ?_⟩, hright u f⟩
        rw [heval]
        have h1 : (fun i : Fin B => ofPair (u, f) ⟨i.val + j * B, by nlinarith [i.isLt]⟩) = u :=
          congrArg Prod.fst (hright u f)
        rw [h1]
        exact hue)
  change evalProb (toFinTree (K * B) (shiftTree (j * B) t)) Y = evalProb (toFinTree B t) Yj
  rw [evalProb_eq_iff, hcard_good, hcard_tot]
  push_cast
  rw [← mul_assoc, evalProb_mul_card_completions]

/-- **Bernoulli product law for `repeatTreeAux`**: `evalProb` of `repeatTreeAux t B K thresh`
on `Y` equals the probability that `K` independent Bernoulli random variables with parameters
`p_j = evalProb (toFinTree B t) (block j Y)` sum to at least `thresh`. -/
theorem evalProb_repeatTreeAux_eq_bernoulli {B K thresh : ℕ} (t : DecisionTree ℕ Bool)
    (hro : IsReadOnce (toFinTree B t)) (hlt : ∀ v ∈ queriesSet t, v < B)
    (Y : PartialAssignment (Fin (K * B))) :
    let bern (j : Fin K) : PMF Bool :=
      bernoulliPMF (evalProb (toFinTree B t)
        (fun i : Fin B => Y ⟨i.val + j.val * B, by nlinarith [i.isLt, j.isLt]⟩))
        (evalProb_nonneg _ _) (evalProb_le_one _ _)
    ∀ (rem : ℕ) (hrem : rem ≤ K) (ones : ℕ),
      evalProb (toFinTree (K * B) (repeatTreeAux t B K thresh rem ones)) Y =
        ((PMF.pi fun i : Fin rem => bern ⟨K - rem + i.val, by omega⟩).toOuterMeasure
          {ω : Fin rem → Bool |
            thresh ≤ ones + (Finset.univ.filter fun i : Fin rem => ω i = true).card}).toReal := by
  intro bern rem
  induction rem with
  | zero =>
    intro _ ones
    simp only [repeatTreeAux_zero, toFinTree_leaf, evalProb_leaf, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    rw [PMF.toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_unique, PMF.pi_apply, Fin.prod_univ_zero,
      ENNReal.toReal_one, one_mul]
    by_cases h : thresh ≤ ones <;> simp [h]
  | succ rem ih =>
    intro hrem ones
    set j := K - (rem + 1)
    have hjK : j < K := by omega
    have hshift_lt : ∀ v ∈ queriesSet (shiftTree (j * B) t), v < K * B := fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_queriesSet_shiftTree.1 hv
      have := hlt w hw
      nlinarith
    simp only [repeatTreeAux_succ]
    rw [toFinTree_dtBind _ _ hshift_lt]
    have hmemB : ∀ (z : DecisionTree ℕ Bool) (w : ℕ) (hwB : w < B),
        w ∈ queriesSet z → (∀ x ∈ queriesSet z, x < B) →
        (⟨w, hwB⟩ : Fin B) ∈ queriesSet (toFinTree B z) := by
      intro z
      induction z with
      | leaf _ => intro _ _ h; simp at h
      | node a z₀ z₁ iz₀ iz₁ =>
        intro w hwB hwz hlz
        have ha : a < B := hlz a (by simp)
        simp only [toFinTree_node, ha, ↓reduceDIte, queriesSet_node, Finset.mem_insert,
          Finset.mem_union] at hwz ⊢
        rcases hwz with rfl | h0 | h1
        · left; rfl
        · right; left; exact iz₀ w hwB h0 (fun x hx => hlz x (by simp [hx]))
        · right; right; exact iz₁ w hwB h1 (fun x hx => hlz x (by simp [hx]))
    have hro_shift : IsReadOnce (toFinTree (K * B) (shiftTree (j * B) t)) := by
      have haux : ∀ (u : DecisionTree ℕ Bool),
          IsReadOnce (toFinTree B u) → (∀ v ∈ queriesSet u, v < B) →
          IsReadOnce (toFinTree (K * B) (shiftTree (j * B) u)) := by
        intro u
        induction u with
        | leaf b => simp
        | node v u₀ u₁ ih₀ ih₁ =>
          intro hru hlu
          have hv : v < B := hlu v (by simp)
          have hvK : v + j * B < K * B := by nlinarith
          simp only [toFinTree_node, hv, ↓reduceDIte] at hru
          simp only [shiftTree_node, toFinTree_node, hvK, ↓reduceDIte]
          refine IsReadOnce.node ?_ ?_
            (ih₀ hru.left (fun w hw => hlu w (by simp [hw])))
            (ih₁ hru.right (fun w hw => hlu w (by simp [hw])))
          · intro hm
            obtain ⟨w, hw, hEq⟩ := mem_queriesSet_shiftTree.1 (mem_queriesSet_toFinTree_val hm)
            have hEq' : w = v := by dsimp only at hEq; omega
            subst hEq'
            exact hru.not_mem_left (hmemB u₀ w hv hw (fun x hx => hlu x (by simp [hx])))
          · intro hm
            obtain ⟨w, hw, hEq⟩ := mem_queriesSet_shiftTree.1 (mem_queriesSet_toFinTree_val hm)
            have hEq' : w = v := by dsimp only at hEq; omega
            subst hEq'
            exact hru.not_mem_right (hmemB u₁ w hv hw (fun x hx => hlu x (by simp [hx])))
      exact haux t hro hlt
    have hq_rem : ∀ (r : ℕ) (hr : r ≤ K) (o : ℕ) (v : ℕ),
        v ∈ queriesSet (repeatTreeAux t B K thresh r o) → (K - r) * B ≤ v := by
      intro r
      induction r with
      | zero => intro _ _ _ h; simp at h
      | succ r ihr =>
        intro hr o v hv
        simp only [repeatTreeAux_succ] at hv
        have hsub := queriesSet_dtBind_subset _ _ hv
        simp only [Finset.mem_union] at hsub
        rcases hsub with (h1 | h2) | h3
        · obtain ⟨w, _, rfl⟩ := mem_queriesSet_shiftTree.1 h1
          omega
        · exact le_trans (Nat.mul_le_mul_right B (by omega : K - (r + 1) ≤ K - r))
            (ihr (by omega) _ v h2)
        · exact le_trans (Nat.mul_le_mul_right B (by omega : K - (r + 1) ≤ K - r))
            (ihr (by omega) _ v h3)
    have hdisj : ∀ b : Bool, Disjoint
        (queriesSet (toFinTree (K * B) (shiftTree (j * B) t)))
        (queriesSet (toFinTree (K * B) (repeatTreeAux t B K thresh rem (if b then ones +
          1 else ones)))) := by
      intro b
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := mem_queriesSet_shiftTree.1 (mem_queriesSet_toFinTree_val hi1)
      obtain ⟨w, hw, hwEq⟩ := h1
      have hwB := hlt w hw
      have h2 := hq_rem rem (by omega) _ i.val (mem_queriesSet_toFinTree_val hi2)
      have : (j + 1) * B ≤ (K - rem) * B := by
        have : j + 1 = K - rem := by omega
        rw [this]
      nlinarith
    rw [evalProb_dtBind_disjoint _ _ hro_shift (hdisj false) (hdisj true),
      evalProb_shiftTree_block hjK t hlt Y]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [ih (by omega) (ones + 1), ih (by omega) ones]
    -- Split `Fin (rem + 1) → Bool` by `Fin.cons` on the `PMF.pi` RHS!
    rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite,
      PMF.toOuterMeasure_toReal_eq_sum_ite]
    have hsum_cons : ∀ F : (Fin (rem + 1) → Bool) → ℝ,
        (∑ ω : Fin (rem + 1) → Bool, F ω) =
        (∑ ω : Fin rem → Bool, F (Fin.cons true ω)) +
        (∑ ω : Fin rem → Bool, F (Fin.cons false ω)) := fun F => by
      have h := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (rem + 1) => Bool)
        (fun p : Bool × (Fin rem → Bool) => F (Fin.cons p.1 p.2)) F (fun _ => rfl)
      rw [← h, Fintype.sum_prod_type]
      simp
    rw [hsum_cons, Finset.mul_sum, Finset.mul_sum]
    set p_j := evalProb (toFinTree B t)
      (fun i : Fin B => Y ⟨i.val + j * B, by nlinarith [i.isLt]⟩)
    have hpj0 : 0 ≤ p_j := evalProb_nonneg _ _
    have hpj1 : p_j ≤ 1 := evalProb_le_one _ _
    have hpi_cons : ∀ (b : Bool) (ω : Fin rem → Bool),
        ((PMF.pi fun i : Fin (rem + 1) => bern ⟨K - (rem + 1) + i.val, by omega⟩)
          (Fin.cons (α := fun _ => Bool) b ω)).toReal =
        (if b then p_j else 1 - p_j) *
        ((PMF.pi fun i : Fin rem => bern ⟨K - rem + i.val, by omega⟩) ω).toReal := by
      intro b ω
      rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
      congr 1
      · simp only [Fin.val_zero, Nat.add_zero, Fin.cons_zero, bern]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact bernoulliPMF_false_toReal _ _ _
        · simp only [↓reduceIte]
          exact bernoulliPMF_true_toReal _ _ _
      · congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Fin.cons_succ, Fin.val_succ]
        congr 2; exact Fin.ext (by dsimp; omega)
    have hcard_cons : ∀ (b : Bool) (ω : Fin rem → Bool),
        ones + (Finset.univ.filter fun i : Fin (rem + 1) =>
          Fin.cons (α := fun _ => Bool) b ω i = true).card =
        (if b then ones + 1 else ones) +
          (Finset.univ.filter fun i : Fin rem => ω i = true).card := by
      intro b ω
      have hc : (Finset.univ.filter fun i : Fin (rem + 1) =>
            Fin.cons (α := fun _ => Bool) b ω i = true).card =
          (if b then 1 else 0) + (Finset.univ.filter fun i : Fin rem => ω i = true).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      cases b <;> simp [hc]; omega
    congr 1
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hpi_cons true ω]
      simp only [Set.mem_ofPred_eq, hcard_cons true ω, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hpi_cons false ω]
      simp only [Set.mem_ofPred_eq, hcard_cons false ω, Bool.false_eq_true, ↓reduceIte]
      ring

/-- **Completeness of `buildRepeatTree` (`main.tex:205-207`)**: for `κ > 0` and
`C ≥ max 2048 (⌈524288 * log (2 / κ)⌉₊ + 1)`, if `φ` is a satisfiable nonempty width-`k` instance,
then `∃ Y ∈ {1, ⊥}^N, evalProb (buildRepeatTree C φ).tree Y ≥ 1 - κ`. -/
theorem evalProb_buildRepeatTree_completeness {k C : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hC1 : 2048 ≤ C) (hC2 : (524288 * Real.log (2 / κ) : ℝ) ≤ (C : ℝ))
    {φ : OneInEKHS} (hφ : φ ≠ []) (hk : IsExactKHS k φ) (hsat : SatisfiableOneIn φ) :
    ∃ Y : PartialAssignment (Fin (buildRepeatTree C φ).numVars), IsOneBot Y ∧
      1 - κ ≤ evalProb (buildRepeatTree C φ).tree Y := by
  classical
  obtain ⟨y, hy1, hy_eq⟩ := evalProb_buildL_completeness hφ hk hsat
  let B := (buildL φ).numVars
  let l := paramL φ
  let K := repeatCopies C φ
  let thresh := repeatThresh C φ
  let Y : PartialAssignment (Fin (K * B)) :=
    fun i => y ⟨i.val % B, Nat.mod_lt _ (by simp [B, numVars_buildL])⟩
  have hY1 : IsOneBot Y := fun i => hy1 _
  refine ⟨Y, hY1, ?_⟩
  have hl1 : 1 ≤ l := paramL_pos φ
  have hKpos : 0 < K := by dsimp [K, repeatCopies]; positivity
  have hL_lt := queriesSet_buildL_lt hφ
  have hL_ro := isReadOnce_buildL hφ hk
  have hbern := evalProb_repeatTreeAux_eq_bernoulli
    (B := B) (K := K) (thresh := thresh)
    (buildLTreeAux φ (numVarsOf φ) l (2 * l + 1) 0 false 0) hL_ro hL_lt Y K le_rfl 0
  simp only [Nat.sub_self, Nat.zero_add] at hbern
  dsimp only [buildRepeatTree] at Y ⊢
  rw [hbern]
  -- Every block of `Y` equals `y`, so each Bernoulli has mean `7 / 8`
  have hYblock : ∀ j : Fin K,
      (fun i : Fin B => Y ⟨i.val + j.val * B, by nlinarith [i.isLt, j.isLt]⟩) = y := by
    intro j; funext i
    simp only [Y, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  let p_bern : Fin K → PMF Bool := fun _ =>
    bernoulliPMF (7 / 8) (by norm_num) (by norm_num)
  have hbern_eq : (fun i : Fin K =>
      bernoulliPMF (evalProb (toFinTree B (buildLTreeAux φ (numVarsOf φ) l (2 * l + 1) 0 false 0))
        (fun r : Fin B => Y ⟨r.val + i.val * B, by nlinarith [r.isLt, i.isLt]⟩))
        (evalProb_nonneg _ _) (evalProb_le_one _ _)) = p_bern := by
    funext j
    simp only [hYblock j, p_bern]
    have heq : evalProb (toFinTree B (buildLTreeAux φ (numVarsOf φ) l (2 * l + 1) 0 false 0)) y =
      7 / 8 :=
      hy_eq
    simp only [heq]
  rw [hbern_eq]
  -- Apply `hoeffding_bernoulli_lower` with margin `γ = 1 / (512 * (Nat.sqrt l + 1))`
  let sl : ℕ := Nat.sqrt l + 1
  let γ : ℝ := 1 / (512 * (sl : ℝ))
  have hγ : 0 < γ := by positivity
  have hsl_le : (sl : ℝ) ≤ 2 * Real.sqrt (l : ℝ) := by
    have h1 : (Nat.sqrt l : ℝ) ≤ Real.sqrt (l : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _), sq]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le l)
    have h2 : (1 : ℝ) ≤ Real.sqrt (l : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl1)
    dsimp [sl]; push_cast; linarith
  have hmargin : (thresh : ℝ) / (K : ℝ) ≤ 7 / 8 - γ := by
    have h1 : (thresh : ℝ) ≤ (7 * (K : ℝ)) / 8 - ((K : ℝ) / (256 * (sl : ℝ)) - 1) := by
      have ha : (((7 * K) / 8 : ℕ) : ℝ) ≤ (7 * (K : ℝ)) / 8 := by
        have := Nat.div_mul_le_self (7 * K) 8
        have hR : (((7 * K) / 8 : ℕ) : ℝ) * 8 ≤ 7 * (K : ℝ) := by exact_mod_cast this
        linarith
      have hb : (K : ℝ) / (256 * (sl : ℝ)) - 1 ≤ ((K / (256 * sl) : ℕ) : ℝ) := by
        have hR : (K : ℝ) ≤ (256 * (sl : ℝ)) * (((K / (256 * sl) : ℕ) : ℝ) + 1) := by
          have : K ≤ 256 * sl * (K / (256 * sl) + 1) :=
            le_of_lt (Nat.lt_mul_div_succ K (by positivity : 0 < 256 * sl))
          exact_mod_cast this
        have hpos : (0 : ℝ) < 256 * (sl : ℝ) := by positivity
        rw [sub_le_iff_le_add, div_le_iff₀ hpos]
        linarith
      have hsub : K / (256 * sl) ≤ (7 * K) / 8 := by
        have h256 : 8 ≤ 256 * sl := by omega
        have h1' : K / (256 * sl) ≤ K / 8 := Nat.div_le_div_left h256 (by norm_num)
        have h2' : K / 8 ≤ (7 * K) / 8 := Nat.div_le_div_right (by omega)
        omega
      change (((7 * K) / 8 - K / (256 * sl) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_sub hsub]
      linarith
    have hK_ge : 1024 * (sl : ℝ) ≤ (K : ℝ) := by
      have h1 : sl ≤ 2 * l := by
        have := Nat.sqrt_le_self l; dsimp [sl]; omega
      have h2 : 1024 * sl ≤ 2048 * l := by omega
      have h3 : 2048 * l ≤ K := Nat.mul_le_mul_right l hC1
      exact_mod_cast h2.trans h3
    have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_le_iff₀ hKposR]
    have hinv : 1 ≤ (K : ℝ) / (512 * (sl : ℝ)) - 1 := by
      have hpos : (0 : ℝ) < 512 * (sl : ℝ) := by positivity
      rw [le_sub_iff_add_le, le_div_iff₀ hpos]
      linarith
    have hfinal : (7 * (K : ℝ)) / 8 - ((K : ℝ) / (256 * (sl : ℝ)) - 1) ≤
        (7 / 8 - 1 / (512 * (sl : ℝ))) * (K : ℝ) := by
      have hne : (sl : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hinv ⊢
      linarith
    exact h1.trans hfinal
  have hmean : (∑ _i : Fin K, (p_bern _i true).toReal) / (K : ℝ) = 7 / 8 := by
    simp only [p_bern, bernoulliPMF_true_toReal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hne : (K : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hhoeff := hoeffding_bernoulli_lower p_bern hγ
  have hcompl : 1 - ((PMF.pi p_bern).toOuterMeasure
      {ω : Fin K → Bool | thresh ≤ (Finset.univ.filter fun i => ω i = true).card}).toReal ≤
      ((PMF.pi p_bern).toOuterMeasure
        {ω : Fin K → Bool | (∑ i : Fin K, if ω i then (1 : ℝ) else 0) / (K : ℝ) ≤
          (∑ i : Fin K, (p_bern i true).toReal) / (K : ℝ) - γ}).toReal := by
    -- Complement event: `¬(thresh ≤ count)` implies `count / K ≤ 7/8 - γ`
    have hsub_ev : {ω : Fin K → Bool |
        ¬(thresh ≤ (Finset.univ.filter fun i => ω i = true).card)} ⊆
        {ω : Fin K → Bool | (∑ i : Fin K, if ω i then (1 : ℝ) else 0) / (K : ℝ) ≤
          (∑ i : Fin K, (p_bern i true).toReal) / (K : ℝ) - γ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
      rw [hmean]
      have hsum_eq : (∑ i : Fin K, if ω i then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i => ω i = true).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hsum_eq]
      have hltR : ((Finset.univ.filter fun i => ω i = true).card : ℝ) ≤ (thresh : ℝ) := by
        exact_mod_cast hω.le
      have hdiv : ((Finset.univ.filter fun i => ω i = true).card : ℝ) / (K : ℝ) ≤
          (thresh : ℝ) / (K : ℝ) := by gcongr
      exact hdiv.trans hmargin
    have htot1 : ((PMF.pi p_bern).toOuterMeasure
        {ω : Fin K → Bool | thresh ≤ (Finset.univ.filter fun i => ω i = true).card}).toReal +
        ((PMF.pi p_bern).toOuterMeasure
          {ω : Fin K → Bool | ¬(thresh ≤ (Finset.univ.filter fun i => ω i = true).card)}).toReal =
            1 := by
      exact PMF.toOuterMeasure_toReal_add_compl (PMF.pi p_bern) _
    have hmono_ev : ((PMF.pi p_bern).toOuterMeasure
        {ω : Fin K → Bool | ¬(thresh ≤ (Finset.univ.filter fun i => ω i = true).card)}).toReal ≤
        ((PMF.pi p_bern).toOuterMeasure
          {ω : Fin K → Bool | (∑ i : Fin K, if ω i then (1 : ℝ) else 0) / (K : ℝ) ≤
            (∑ i : Fin K, (p_bern i true).toReal) / (K : ℝ) - γ}).toReal := by
      rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hsub_ev h1) h2
      · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
      · exact le_rfl
    linarith
  have hexp_le : Real.exp (-2 * γ ^ 2 * (K : ℝ)) ≤ κ := by
    have hprod : Real.log (2 / κ) ≤ 2 * γ ^ 2 * (K : ℝ) := by
      have hsl2 : (sl : ℝ) ^ 2 ≤ 4 * (l : ℝ) := by
        have hsq : (sl : ℝ) ^ 2 ≤ (2 * Real.sqrt (l : ℝ)) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
      have h1 : (C : ℝ) / 524288 ≤ 2 * γ ^ 2 * (K : ℝ) := by
        have hK_eq : (K : ℝ) = (C : ℝ) * (l : ℝ) := by exact_mod_cast rfl
        rw [hK_eq]
        dsimp only [γ]
        have hpos_sl : (0 : ℝ) < (sl : ℝ) ^ 2 := by positivity
        have h2 : 2 * (1 / (512 * (sl : ℝ))) ^ 2 * ((C : ℝ) * (l : ℝ)) =
            (C : ℝ) * (l : ℝ) / (131072 * (sl : ℝ) ^ 2) := by ring
        rw [h2, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    calc Real.exp (-2 * γ ^ 2 * (K : ℝ))
        ≤ Real.exp (-Real.log (2 / κ)) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp (Real.log (2 / κ)))⁻¹ := Real.exp_neg _
      _ = (2 / κ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = κ / 2 := by field_simp
      _ ≤ κ := by linarith
  linarith

/-- **Soundness of `buildRepeatTree` (`main.tex:208-210`)**: for `κ > 0` and
`C ≥ max 2048 (⌈524288 * log (2 / κ)⌉₊ + 1)`, if every assignment satisfies at most `1 / 2` of the
clauses of a nonempty width-`k` instance `φ`, then for every `Y ∈ {1, ⊥}^N`,
`evalProb (buildRepeatTree C φ).tree Y < κ`. -/
theorem evalProb_buildRepeatTree_soundness {k C : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hC1 : 2048 ≤ C) (hC2 : (524288 * Real.log (2 / κ) : ℝ) < (C : ℝ))
    {φ : OneInEKHS} (hφ : φ ≠ []) (hk : IsExactKHS k φ)
    (hsnd : ∀ α : ℕ → Bool, satFracOneIn φ α ≤ 1 / 2)
    (Y : PartialAssignment (Fin (buildRepeatTree C φ).numVars)) (hY1 : IsOneBot Y) :
    evalProb (buildRepeatTree C φ).tree Y < κ := by
  classical
  let B := (buildL φ).numVars
  let l := paramL φ
  let K := repeatCopies C φ
  let thresh := repeatThresh C φ
  have hl1 : 1 ≤ l := paramL_pos φ
  have hKpos : 0 < K := by dsimp [K, repeatCopies]; positivity
  have hL_lt := queriesSet_buildL_lt hφ
  have hL_ro := isReadOnce_buildL hφ hk
  have hbern := evalProb_repeatTreeAux_eq_bernoulli
    (B := B) (K := K) (thresh := thresh)
    (buildLTreeAux φ (numVarsOf φ) l (2 * l + 1) 0 false 0) hL_ro hL_lt Y K le_rfl 0
  simp only [Nat.sub_self, Nat.zero_add] at hbern
  dsimp only [buildRepeatTree] at Y ⊢
  rw [hbern]
  let p_bern : Fin K → PMF Bool := fun j =>
    bernoulliPMF (evalProb (buildL φ).tree
      (fun i : Fin B => Y ⟨i.val + j.val * B, by nlinarith [i.isLt, j.isLt]⟩))
      (evalProb_nonneg _ _) (evalProb_le_one _ _)
  let sl : ℕ := Nat.sqrt l + 1
  let γ : ℝ := 1 / (512 * (sl : ℝ))
  have hγ : 0 < γ := by positivity
  have hmean_le : (∑ j : Fin K, (p_bern j true).toReal) / (K : ℝ) ≤
      7 / 8 - 1 / (128 * Real.sqrt (l : ℝ)) := by
    have hpt : ∀ j : Fin K, (p_bern j true).toReal ≤ 7 / 8 - 1 / (128 * Real.sqrt (l : ℝ)) := by
      intro j
      simp only [p_bern, bernoulliPMF_true_toReal]
      exact evalProb_buildL_soundness hφ hk hsnd _ (fun i => hY1 _)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_le_iff₀ hKposR]
    linarith
  have hmargin : (∑ j : Fin K, (p_bern j true).toReal) / (K : ℝ) + γ ≤ (thresh : ℝ) / (K : ℝ) := by
    have h1 : (7 * (K : ℝ)) / 8 - 1 - (K : ℝ) / (256 * (sl : ℝ)) ≤ (thresh : ℝ) := by
      have ha : (7 * (K : ℝ)) / 8 - 1 ≤ (((7 * K) / 8 : ℕ) : ℝ) := by
        have hlt : 7 * K < 8 * ((7 * K) / 8 + 1) := by
          have := Nat.lt_mul_div_succ (7 * K) (by norm_num : 0 < 8)
          rw [Nat.mul_comm] at this; omega
        have hR : (7 * (K : ℝ)) ≤ 8 * ((((7 * K) / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
        linarith
      have hb : ((K / (256 * sl) : ℕ) : ℝ) ≤ (K : ℝ) / (256 * (sl : ℝ)) := by
        have := Nat.div_mul_le_self K (256 * sl)
        have hR : ((K / (256 * sl) : ℕ) : ℝ) * (256 * (sl : ℝ)) ≤ (K : ℝ) := by exact_mod_cast this
        rw [le_div_iff₀ (by positivity)]
        exact hR
      have hsub : K / (256 * sl) ≤ (7 * K) / 8 := by
        have h256 : 8 ≤ 256 * sl := by omega
        have h1' : K / (256 * sl) ≤ K / 8 := Nat.div_le_div_left h256 (by norm_num)
        have h2' : K / 8 ≤ (7 * K) / 8 := Nat.div_le_div_right (by omega)
        omega
      change _ ≤ (((7 * K) / 8 - K / (256 * sl) : ℕ) : ℝ)
      rw [Nat.cast_sub hsub]
      linarith
    have hsl_gt : Real.sqrt (l : ℝ) < (sl : ℝ) := by
      have hlt : l < (Nat.sqrt l + 1) * (Nat.sqrt l + 1) := Nat.lt_succ_sqrt l
      have hR : (l : ℝ) < ((sl : ℝ)) ^ 2 := by dsimp [sl]; rw [sq]; exact_mod_cast hlt
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (sl : ℝ))]
      exact Real.sqrt_lt_sqrt (by positivity) hR
    have hδ_gt : 1 / (128 * (sl : ℝ)) ≤ 1 / (128 * Real.sqrt (l : ℝ)) := by
      gcongr
    have hK_ge : 1024 * (sl : ℝ) ≤ (K : ℝ) := by
      have h1' : sl ≤ 2 * l := by have := Nat.sqrt_le_self l; dsimp [sl]; omega
      have h2' : 1024 * sl ≤ 2048 * l := by omega
      have h3' : 2048 * l ≤ K := Nat.mul_le_mul_right l hC1
      exact_mod_cast h2'.trans h3'
    have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
    rw [le_div_iff₀ hKposR]
    have hstep : (7 / 8 - 1 / (128 * (sl : ℝ)) + γ) * (K : ℝ) ≤
        (7 * (K : ℝ)) / 8 - 1 - (K : ℝ) / (256 * (sl : ℝ)) := by
      have hinv : 1 ≤ (K : ℝ) / (512 * (sl : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      dsimp only [γ]
      have hne : (sl : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hinv ⊢
      linarith
    have hstep0 : ((∑ j : Fin K, (p_bern j true).toReal) / (K : ℝ) + γ) * (K : ℝ) ≤
        (7 / 8 - 1 / (128 * (sl : ℝ)) + γ) * (K : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hKposR.le
      linarith
    exact hstep0.trans (hstep.trans h1)
  have hsub_ev : {ω : Fin K → Bool | thresh ≤ (Finset.univ.filter fun i => ω i = true).card} ⊆
      {ω : Fin K → Bool | (∑ i : Fin K, if ω i then (1 : ℝ) else 0) / (K : ℝ) ≥
        (∑ i : Fin K, (p_bern i true).toReal) / (K : ℝ) + γ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢
    have hsum_eq : (∑ i : Fin K, if ω i then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i => ω i = true).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hsum_eq]
    have hgeR : (thresh : ℝ) ≤ ((Finset.univ.filter fun i => ω i = true).card : ℝ) := by
      exact_mod_cast hω
    have hdiv : (thresh : ℝ) / (K : ℝ) ≤
        ((Finset.univ.filter fun i => ω i = true).card : ℝ) / (K : ℝ) := by gcongr
    exact hmargin.trans hdiv
  have hmono_ev : ((PMF.pi p_bern).toOuterMeasure
      {ω : Fin K → Bool | thresh ≤ (Finset.univ.filter fun i => ω i = true).card}).toReal ≤
      ((PMF.pi p_bern).toOuterMeasure
        {ω : Fin K → Bool | (∑ i : Fin K, if ω i then (1 : ℝ) else 0) / (K : ℝ) ≥
          (∑ i : Fin K, (p_bern i true).toReal) / (K : ℝ) + γ}).toReal := by
    rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsub_ev h1) h2
    · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hhoeff := hoeffding_bernoulli_upper p_bern hγ
  have hexp_lt : Real.exp (-2 * γ ^ 2 * (K : ℝ)) < κ := by
    have hprod : Real.log (2 / κ) < 2 * γ ^ 2 * (K : ℝ) := by
      have hsl_le : (sl : ℝ) ≤ 2 * Real.sqrt (l : ℝ) := by
        have h1 : (Nat.sqrt l : ℝ) ≤ Real.sqrt (l : ℝ) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg _), sq]
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le l)
        have h2 : (1 : ℝ) ≤ Real.sqrt (l : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl1)
        dsimp [sl]; push_cast; linarith
      have hsl2 : (sl : ℝ) ^ 2 ≤ 4 * (l : ℝ) := by
        have hsq : (sl : ℝ) ^ 2 ≤ (2 * Real.sqrt (l : ℝ)) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
      have h1 : (C : ℝ) / 524288 ≤ 2 * γ ^ 2 * (K : ℝ) := by
        have hK_eq : (K : ℝ) = (C : ℝ) * (l : ℝ) := by exact_mod_cast rfl
        rw [hK_eq]
        dsimp only [γ]
        have h2 : 2 * (1 / (512 * (sl : ℝ))) ^ 2 * ((C : ℝ) * (l : ℝ)) =
            (C : ℝ) * (l : ℝ) / (131072 * (sl : ℝ) ^ 2) := by ring
        rw [h2, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    calc Real.exp (-2 * γ ^ 2 * (K : ℝ))
        < Real.exp (-Real.log (2 / κ)) := Real.exp_lt_exp.2 (by linarith)
      _ = (Real.exp (Real.log (2 / κ)))⁻¹ := Real.exp_neg _
      _ = (2 / κ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = κ / 2 := by field_simp
      _ < κ := by linarith
  exact lt_of_le_of_lt (hmono_ev.trans hhoeff) hexp_lt

end Papers.arxiv_2304_02781
