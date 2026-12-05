module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.Defs
public import Papers.arxiv_2302_13330.Properties
public import Papers.arxiv_2302_13330.PathCleanup

/-!
# Disjoint 3-Vertex Block-Splicing Batch and Dyadic Path Absorption Schedule

Window continuation combinators, two-window 3-vertex block-arming and block-splicing batches on
`Graph (Fin n) ℕ`, and the dyadic path-absorption schedule reducing remaining uncovered vertices
from `u₀ ≤ n / 20` down to `⌈n^{1/4}⌉ + 2` under standard Lean axioms for *Power of $k$ Choices
in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `schedCont`, `historyPMF_schedCont_self`, `prob_schedWindow`: window-schedule continuation
  lifting a `List (WindowRule n)` onto a prior strategy `S₁` and propagating window transitions.
* `outList`, `mem_outList_iff`, `nodup_outList`, `length_outList`: ordered list of vertices
  outside a path list `L`.
* `spliceBatchRules`, `totalWindowLen_spliceBatchRules`, `prob_spliceBatch_transition`: two-window
  arming and 3-vertex block-splicing batch reducing the vertex deficit from `u_max` to `u_rem`.
* `xFourth`, `rFour`, `qEnd`, `dyadicQ`, `dyadicSchedule`, `finalU`, `dyadicSchedule_bounds`:
  fourth-root scale `n^{1/4}` and dyadic halving schedule of total duration
  `≤ 80 √(u₀ n) + fuel` and failure probability `≤ fuel * 2 exp(-n^{1/4} / 8)`.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 path absorption clean-up (`\label{sec:ham_upperbound}`, lines 645--648):
  `spliceBatchRules`, `prob_spliceBatch_transition`, `dyadicSchedule`, `dyadicSchedule_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 1: Window Schedule Continuation and History-Slice Utilities -/

section WindowContinuation

/-- Lift a sequential `WindowRule` schedule starting at round `t₁` onto a prior `k`-strategy
`S₁` using the first offered square. -/
noncomputable def schedCont (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) : SemiRandomStrategy n k :=
  S₁.appendAfter t₁
    (SemiRandomStrategy.ofDet fun t hist (sq : Fin k → Fin n) ↦
      (⟨0, NeZero.pos k⟩, runSchedule ws t₁ t hist (sq ⟨0, NeZero.pos k⟩)))

/-- Explicit defining equation of `schedCont`. -/
theorem schedCont_def (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) :
    schedCont t₁ ws S₁ = S₁.appendAfter t₁
      (SemiRandomStrategy.ofDet fun t hist (sq : Fin k → Fin n) ↦
        (⟨0, NeZero.pos k⟩, runSchedule ws t₁ t hist (sq ⟨0, NeZero.pos k⟩))) := (rfl)

/-- Up to round `t₁`, `schedCont t₁ ws S₁` has the exact same history distribution as `S₁`. -/
@[simp] theorem historyPMF_schedCont_self (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) :
    (schedCont t₁ ws S₁).historyPMF t₁ = S₁.historyPMF t₁ :=
  SemiRandomStrategy.historyPMF_appendAfter_self t₁ S₁ _

/-- Transport `historyPMF.toMeasure.real` across equal round indices `a = b`. -/
theorem historyPMF_measureReal_eq_of_eq {n k a b : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) (h : a = b) :
    (S.historyPMF a).toMeasure.real {hist | P (semiRandomGraphOfHist hist)} =
      (S.historyPMF b).toMeasure.real {hist | P (semiRandomGraphOfHist hist)} := by
  subst h; rfl

private lemma card_squares_first_mem {n k : ℕ} [NeZero n] [NeZero k] (U : Finset (Fin n)) :
    ((U.card : ℝ) / (n : ℝ)) * ((n : ℝ) ^ k) =
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ sq ⟨0, NeZero.pos k⟩ ∈ U).card : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (NeZero.pos k)).symm⟩
  have hbij : (Finset.univ.filter fun sq : Fin (m + 1) → Fin n ↦ sq ⟨0, NeZero.pos _⟩ ∈ U).card =
      (U ×ˢ (Finset.univ : Finset (Fin m → Fin n))).card :=
    Finset.card_bij (fun sq _ ↦ (sq 0, fun j : Fin m ↦ sq j.succ))
      (fun sq hsq ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hsq).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦
        Fin.cases (Prod.mk.inj heq).1 (fun j ↦ congrFun (Prod.mk.inj heq).2 j) i)
      (fun pair hp ↦ ⟨Fin.cons pair.1 pair.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hp).1⟩,
        by ext <;> simp⟩)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_succ', ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Window probability transition bound for any `WindowRule` inside `schedCont`. -/
theorem prob_schedWindow {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (w : WindowRule n) (S₁ : SemiRandomStrategy n k)
    (Start : (Fin (t₁ + totalWindowLen ws₁) → Fin n × Fin n) → Prop)
    (Finish : (Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n) → Prop)
    (Phi : ∀ s : ℕ, s ≤ w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) → ℕ)
    (GoodU : ∀ s : ℕ, s < w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) →
      Finset (Fin n))
    (M : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hM : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε) * (w.len : ℝ))
    (hmono : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) →
        Phi s hs.le hist ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_inc : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        u ∈ GoodU s hs hist →
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_card : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        p * (n : ℝ) ≤ ((GoodU s hs hist).card : ℝ))
    (hfin : ∀ hist : Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n,
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ w.len)) → M ≤ Phi w.len le_rfl hist →
        Finish hist) :
    let S := schedCont t₁ (ws₁ ++ w :: ws₂) S₁
    (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real {hist₀ | Start hist₀} -
        Real.exp (-(w.len : ℝ) * ε ^ 2 / (2 * p)) ≤
      (S.historyPMF (t₁ + totalWindowLen ws₁ + w.len)).toMeasure.real {hist | Finish hist} := by
  classical
  dsimp only
  let S := schedCont t₁ (ws₁ ++ w :: ws₂) S₁
  let T₀ := t₁ + totalWindowLen ws₁
  let ch : ∀ s : ℕ, s < w.len → (Fin (T₀ + s) → Fin n × Fin n) → (Fin k → Fin n) →
      Fin k × Fin n := fun s hs hist sq ↦
    (⟨0, NeZero.pos k⟩,
      w.act T₀ (T₀ + s) (Nat.le_add_right T₀ s) (by omega) hist (sq ⟨0, NeZero.pos k⟩))
  have hch : ∀ (s : ℕ) (hs : s < w.len) (hist : Fin (T₀ + s) → Fin n × Fin n)
      (sq : Fin k → Fin n), S.choose (T₀ + s) hist sq = PMF.pure (ch s hs hist sq) := by
    intro s hs hist sq; dsimp only [S, schedCont]
    rw [SemiRandomStrategy.appendAfter_choose_ge (by omega), SemiRandomStrategy.ofDet_choose]
    congr 2; exact runSchedule_window ws₁ ws₂ w (Nat.le_add_right T₀ s) (by omega) hist _
  refine prob_window_lt_le_exp S T₀ w.len ch hch Start Finish Phi M hp0 hp1 hε hM
    (fun s hs hist sq hst ↦ hmono s hs hist (sq ⟨0, NeZero.pos k⟩) hst)
    (fun s hs hist hst hlt ↦ ?_) hfin
  have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist) ⊆
      Finset.univ.filter fun sq : Fin k → Fin n ↦
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (ch s hs hist sq).1, (ch s hs hist sq).2)) := fun sq hsq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgood_inc s hs hist (sq ⟨0, NeZero.pos k⟩) hst hlt (Finset.mem_filter.mp hsq).2⟩
  have hcard_le : ((Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist).card : ℝ) ≤ _ :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [← card_squares_first_mem (GoodU s hs hist)] at hcard_le
  have hp_le : p ≤ ((GoodU s hs hist).card : ℝ) / (n : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr (hgood_card s hs hist hst hlt)
  exact (mul_le_mul_of_nonneg_right hp_le (pow_nonneg (Nat.cast_nonneg n) k)).trans hcard_le

/-- Prefix projection identity for `Fin.snoc`. -/
theorem snoc_comp_castLE {α : Type*} {a b : ℕ} (hab : a ≤ b) (f : Fin b → α) (x : α) :
    (Fin.snoc (α := fun _ ↦ α) f x) ∘ Fin.castLE (Nat.le_succ_of_le hab) =
      f ∘ Fin.castLE hab :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ α) x f (Fin.castLE hab i)

/-- Invariance of an earlier `histSlice` under appending a future edge via `Fin.snoc`. -/
theorem histSlice_snoc_prefix {n T₁ a b : ℕ} (hab : T₁ + a ≤ b)
    (hist : Fin b → Fin n × Fin n) (uv : Fin n × Fin n) :
    histSlice (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) T₁ a (Nat.le_succ_of_le hab) =
      histSlice hist T₁ a hab := by
  rw [← histSlice_castLE (Nat.le_succ_of_le hab) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)
    T₁ a le_rfl, snoc_comp_castLE hab hist uv, histSlice_castLE hab hist T₁ a le_rfl]

/-- `longestPathList G` is duplicate-free. -/
theorem nodup_longestPathList {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    (longestPathList G).Nodup :=
  ((isPathList_def _ _).mp (isPathList_longestPathList G)).2.1

/-- If `hasPathOrderGe m G` holds, then `m ≤ (longestPathList G).length`. -/
theorem length_longestPathList_ge_of_hasPathOrderGe {n m : ℕ} [NeZero n]
    {G : Graph (Fin n) ℕ} (hG : hasPathOrderGe m G) : m ≤ (longestPathList G).length := by
  rw [length_longestPathList]; exact (hasPathOrderGe_iff_le_maxPathLen G).mp hG

/-- If `hasPathOrderGe n G` holds, then `(longestPathList G).length = n`. -/
theorem length_longestPathList_eq_n {n : ℕ} [NeZero n]
    {G : Graph (Fin n) ℕ} (hG : hasPathOrderGe n G) : (longestPathList G).length = n := by
  have h1 := length_longestPathList_ge_of_hasPathOrderGe hG
  have h2 : (longestPathList G).length ≤ n := by rw [length_longestPathList]; exact maxPathLen_le G
  omega

private lemma card_filter_notMem_list {m : ℕ} (L : List ℕ) :
    m - L.length ≤ (Finset.univ.filter fun j : Fin m ↦ j.1 ∉ L).card := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j ↦ j.1 ∈ L)
  simp only [Finset.card_univ, Fintype.card_fin] at hadd
  have hle : (Finset.univ.filter fun j : Fin m ↦ j.1 ∈ L).card ≤ L.toFinset.card := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
  have hto : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  omega

/-- Ordered list of vertices in `Fin n` not appearing in `L`. -/
def outList (n : ℕ) (L : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v ↦ decide (v ∉ L)

/-- Explicit defining equation of `outList`. -/
theorem outList_def (n : ℕ) (L : List (Fin n)) :
    outList n L = (List.finRange n).filter fun v ↦ decide (v ∉ L) := (rfl)

/-- Membership characterization for `outList`. -/
@[simp] theorem mem_outList_iff {n : ℕ} {L : List (Fin n)} {v : Fin n} :
    v ∈ outList n L ↔ v ∉ L := by simp [outList]

/-- `outList n L` is duplicate-free. -/
theorem nodup_outList (n : ℕ) (L : List (Fin n)) : (outList n L).Nodup :=
  (List.nodup_finRange n).filter _

/-- When `L` is duplicate-free, `(outList n L).length = n - L.length`. -/
theorem length_outList {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup) :
    (outList n L).length = n - L.length := by
  classical
  have hfin : (outList n L).toFinset = Finset.univ \ L.toFinset := by
    ext v; simp [mem_outList_iff]
  rw [← List.toFinset_card_of_nodup (nodup_outList n L), hfin,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hnd]

end WindowContinuation

/-! ### Section 2: Unified Two-Window Disjoint Block-Splicing Batch -/

section SplicingBatch

private def findUnarmedMid {n : ℕ} (L : List (Fin n)) (armed : List ℕ) (u : Fin n) : Option ℕ :=
  ((List.range (L.length / 3)).filter fun j ↦
    decide (j ∉ armed ∧ L[3 * j + 1]? = some u)).head?

private lemma findUnarmedMid_some_spec {n : ℕ} {L : List (Fin n)} {armed : List ℕ} {u : Fin n}
    {j : ℕ} (h : findUnarmedMid L armed u = some j) :
    j < L.length / 3 ∧ j ∉ armed ∧ L[3 * j + 1]? = some u := by
  simpa [List.mem_filter, List.mem_range] using List.mem_of_head? h

private lemma findUnarmedMid_isSome_of_exists {n : ℕ} {L : List (Fin n)} {armed : List ℕ}
    {u : Fin n} {j : ℕ} (hj : j < L.length / 3) (hnot : j ∉ armed)
    (hu : L[3 * j + 1]? = some u) : (findUnarmedMid L armed u).isSome := by
  rw [Option.isSome_iff_ne_none]; intro hnone
  have hemp := List.head?_eq_none_iff.mp hnone
  have hmem : j ∈ (List.range (L.length / 3)).filter fun j' ↦
      decide (j' ∉ armed ∧ L[3 * j' + 1]? = some u) := by simp [hj, hnot, hu]
  rw [hemp] at hmem; exact List.not_mem_nil hmem

private def armTarget {n : ℕ} (out : List (Fin n)) (q : ℕ) (armed : List ℕ) : Option (Fin n) :=
  if armed.length < out.length * q then out[armed.length / q]? else none

private def armStep {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (uv : Fin n × Fin n) : List ℕ :=
  match armTarget out q armed, findUnarmedMid L armed uv.1 with
  | some z, some j => if uv.2 = z then armed ++ [j] else armed
  | _, _ => armed

private lemma length_armStep_ge {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (uv : Fin n × Fin n) : armed.length ≤ (armStep L out q armed uv).length := by
  dsimp only [armStep]
  cases armTarget out q armed with
  | none => exact le_rfl
  | some z =>
    cases findUnarmedMid L armed uv.1 with
    | none => exact le_rfl
    | some j => dsimp only; split_ifs <;> simp

private def armedBlocks {n : ℕ} (L out : List (Fin n)) (q : ℕ)
    (slice₁ : List (Fin n × Fin n)) : List ℕ := slice₁.foldl (armStep L out q) []

private lemma armedBlocks_snoc {n : ℕ} (L out : List (Fin n)) (q : ℕ)
    (slice₁ : List (Fin n × Fin n)) (uv : Fin n × Fin n) :
    armedBlocks L out q (slice₁ ++ [uv]) = armStep L out q (armedBlocks L out q slice₁) uv := by
  simp [armedBlocks]

private lemma armedBlocks_inv {n : ℕ} (L out : List (Fin n)) (q : ℕ)
    (slice₁ : List (Fin n × Fin n)) :
    let armed := armedBlocks L out q slice₁
    armed.Nodup ∧ armed.length ≤ out.length * q ∧
      ∀ (idx : ℕ) (hidx : idx < armed.length),
        armed[idx] < L.length / 3 ∧
          ∃ uv ∈ slice₁, L[3 * armed[idx] + 1]? = some uv.1 ∧ out[idx / q]? = some uv.2 := by
  induction slice₁ using List.reverseRecOn with
  | nil => simp [armedBlocks]
  | append_singleton s uv ih =>
    rcases ih with ⟨hnd, hlen, hall⟩
    dsimp only; rw [armedBlocks_snoc]
    let armed := armedBlocks L out q s
    have hall' : ∀ (idx : ℕ) (hidx : idx < armed.length),
        armed[idx] < L.length / 3 ∧
          ∃ uv' ∈ s ++ [uv], L[3 * armed[idx] + 1]? = some uv'.1 ∧
            out[idx / q]? = some uv'.2 := fun idx hidx ↦ by
      obtain ⟨hj, uv', huv', h1, h2⟩ := hall idx hidx
      exact ⟨hj, uv', List.mem_append_left _ huv', h1, h2⟩
    dsimp only [armStep]
    cases htar : armTarget out q armed with
    | none => exact ⟨hnd, hlen, hall'⟩
    | some z =>
      cases hmid : findUnarmedMid L armed uv.1 with
      | none => exact ⟨hnd, hlen, hall'⟩
      | some j =>
        dsimp only
        by_cases heq : uv.2 = z
        · simp only [heq, ↓reduceIte]
          have hlt_sq : armed.length < out.length * q := by
            by_contra hge; simp [armTarget, hge] at htar
          simp only [armTarget, hlt_sq, ↓reduceIte] at htar
          obtain ⟨hj_lt, hj_not, hj_u⟩ := findUnarmedMid_some_spec hmid
          refine ⟨List.Nodup.append hnd (List.nodup_singleton j)
            (fun x hx1 hx2 ↦ hj_not ((List.mem_singleton.mp hx2) ▸ hx1)),
            by simp; omega, fun idx hidx ↦ ?_⟩
          rw [List.length_append, List.length_singleton] at hidx
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
          · simp only [List.getElem_append_left hlt]; exact hall' idx hlt
          · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            exact ⟨hj_lt, uv, List.mem_append_right _ (List.mem_singleton_self _), hj_u,
              heq ▸ htar⟩
        · simp only [heq, ↓reduceIte]; exact ⟨hnd, hlen, hall'⟩

private def findOuterHit {n : ℕ} (L : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (spliced : List (ℕ × ℕ)) (u : Fin n) : Option ℕ :=
  ((List.range armed.length).filter fun k ↦
    decide ((k / q) ∉ spliced.map Prod.fst) &&
      match armed[k]? with
      | some j => decide (L[3 * j]? = some u ∨ L[3 * j + 2]? = some u)
      | none => false).head?

private lemma findOuterHit_some_spec {n : ℕ} {L : List (Fin n)} {q : ℕ} {armed : List ℕ}
    {spliced : List (ℕ × ℕ)} {u : Fin n} {k : ℕ}
    (h : findOuterHit L q armed spliced u = some k) :
    ∃ hk : k < armed.length,
      (k / q) ∉ spliced.map Prod.fst ∧
        (L[3 * armed[k]]? = some u ∨ L[3 * armed[k] + 2]? = some u) := by
  have hmem := List.mem_of_head? h
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  have h2 := hmem.2.2; rw [List.getElem?_eq_getElem hmem.1] at h2
  exact of_decide_eq_true h2

private lemma findOuterHit_isSome_of_exists {n : ℕ} {L : List (Fin n)} {q : ℕ} {armed : List ℕ}
    {spliced : List (ℕ × ℕ)} {u : Fin n} {k : ℕ} (hk : k < armed.length)
    (hnot : (k / q) ∉ spliced.map Prod.fst)
    (hu : L[3 * armed[k]]? = some u ∨ L[3 * armed[k] + 2]? = some u) :
    (findOuterHit L q armed spliced u).isSome := by
  rw [Option.isSome_iff_ne_none]; intro hnone
  have hemp := List.head?_eq_none_iff.mp hnone
  have hmem : k ∈ (List.range armed.length).filter fun k' ↦
      decide ((k' / q) ∉ spliced.map Prod.fst) &&
        match armed[k']? with
        | some j => decide (L[3 * j]? = some u ∨ L[3 * j + 2]? = some u)
        | none => false := by
    rw [List.mem_filter]; refine ⟨List.mem_range.mpr hk, ?_⟩
    rw [List.getElem?_eq_getElem hk]; simp [hnot, hu]
  rw [hemp] at hmem; exact List.not_mem_nil hmem

private def spliceTarget {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (spliced : List (ℕ × ℕ)) (u : Fin n) : Option (Fin n) :=
  if armed.length = out.length * q ∧ 0 < q then
    match findOuterHit L q armed spliced u with
    | some k => out[k / q]?
    | none => none
  else none

private def spliceStep {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (spliced : List (ℕ × ℕ)) (uv : Fin n × Fin n) : List (ℕ × ℕ) :=
  if armed.length = out.length * q ∧ 0 < q then
    match findOuterHit L q armed spliced uv.1 with
    | some k =>
      match out[k / q]?, armed[k]? with
      | some z, some j => if uv.2 = z then spliced ++ [(k / q, j)] else spliced
      | _, _ => spliced
    | none => spliced
  else spliced

private lemma length_spliceStep_ge {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (spliced : List (ℕ × ℕ)) (uv : Fin n × Fin n) :
    spliced.length ≤ (spliceStep L out q armed spliced uv).length := by
  dsimp only [spliceStep]
  split_ifs with hcond
  · cases findOuterHit L q armed spliced uv.1 with
    | none => exact le_rfl
    | some k =>
      dsimp only
      cases out[k / q]? with
      | none => exact le_rfl
      | some z =>
        cases armed[k]? with
        | none => exact le_rfl
        | some j => dsimp only; split_ifs <;> simp
  · exact le_rfl

private def splicedPairs {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (slice₂ : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  slice₂.foldl (spliceStep L out q armed) []

private lemma splicedPairs_snoc {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (slice₂ : List (Fin n × Fin n)) (uv : Fin n × Fin n) :
    splicedPairs L out q armed (slice₂ ++ [uv]) =
      spliceStep L out q armed (splicedPairs L out q armed slice₂) uv := by
  simp [splicedPairs]

private lemma splicedPairs_inv {n : ℕ} (L out : List (Fin n)) (q : ℕ) (armed : List ℕ)
    (slice₂ : List (Fin n × Fin n)) :
    let spliced := splicedPairs L out q armed slice₂
    (spliced.map Prod.fst).Nodup ∧
      ∀ p ∈ spliced, ∃ (k : ℕ) (hk : k < armed.length),
        p.1 < out.length ∧ p.1 = k / q ∧ p.2 = armed[k] ∧
          ∃ uv ∈ slice₂,
            (L[3 * p.2]? = some uv.1 ∨ L[3 * p.2 + 2]? = some uv.1) ∧ out[p.1]? = some uv.2 := by
  induction slice₂ using List.reverseRecOn with
  | nil => simp [splicedPairs]
  | append_singleton s uv ih =>
    rcases ih with ⟨hnd, hall⟩
    dsimp only; rw [splicedPairs_snoc]
    let spliced := splicedPairs L out q armed s
    have hall' : ∀ p ∈ spliced, ∃ (k : ℕ) (hk : k < armed.length),
        p.1 < out.length ∧ p.1 = k / q ∧ p.2 = armed[k] ∧
          ∃ uv' ∈ s ++ [uv],
            (L[3 * p.2]? = some uv'.1 ∨ L[3 * p.2 + 2]? = some uv'.1) ∧
              out[p.1]? = some uv'.2 := fun p hp ↦ by
      obtain ⟨k, hk, hi, h1, h2, uv', huv', hu1, hu2⟩ := hall p hp
      exact ⟨k, hk, hi, h1, h2, uv', List.mem_append_left _ huv', hu1, hu2⟩
    dsimp only [spliceStep]
    split_ifs with hcond
    · cases hhit : findOuterHit L q armed spliced uv.1 with
      | none => exact ⟨hnd, hall'⟩
      | some k =>
        dsimp only
        obtain ⟨hk, hnot, hu⟩ := findOuterHit_some_spec hhit
        have hdiv_lt : k / q < out.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        have hout_get : out[k / q]? = some out[k / q] := List.getElem?_eq_getElem hdiv_lt
        have harm_get : armed[k]? = some armed[k] := List.getElem?_eq_getElem hk
        rw [hout_get, harm_get]; dsimp only
        by_cases heq : uv.2 = out[k / q]
        · simp only [heq, ↓reduceIte, List.map_append, List.map_singleton]
          refine ⟨List.Nodup.append hnd (List.nodup_singleton _)
            (fun x hx1 hx2 ↦ hnot ((List.mem_singleton.mp hx2) ▸ hx1)), fun p hp ↦ ?_⟩
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hall' p hp1
          · obtain rfl := List.mem_singleton.mp hp2
            exact ⟨k, hk, hdiv_lt, rfl, rfl, uv,
              List.mem_append_right _ (List.mem_singleton_self _), hu, heq ▸ hout_get⟩
        · simp only [heq, ↓reduceIte]; exact ⟨hnd, hall'⟩
    · exact ⟨hnd, hall'⟩

private noncomputable def armWindow (n R₁ q : ℕ) [NeZero n] : WindowRule n where
  len := R₁
  act T₁ t hge _ hist _ :=
    let L := longestPathList (semiRandomGraphOfHist (hist ∘ Fin.castLE hge))
    let out := outList n L
    (armTarget out q (armedBlocks L out q (histSlice hist T₁ (t - T₁) (by omega)))).getD 0

private noncomputable def spliceWindow (n R₁ R₂ q : ℕ) [NeZero n] : WindowRule n where
  len := R₂
  act T₂ t hge _ hist u :=
    if hR₁ : R₁ ≤ T₂ then
      let T₁ := T₂ - R₁
      let L := longestPathList (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₁ ≤ t)))
      let out := outList n L
      let armed := armedBlocks L out q (histSlice hist T₁ R₁ (by omega))
      (spliceTarget L out q armed
        (splicedPairs L out q armed (histSlice hist T₂ (t - T₂) (by omega))) u).getD 0
    else 0

/-- Two-window block-arming and 3-vertex block-splicing batch reducing vertex deficit from
`u_max` to `u_rem` with multiplicity `q`. -/
noncomputable def spliceBatchRules (n u_max u_rem q : ℕ) [NeZero n] :
    List (WindowRule n) :=
  let R₁ := 16 * u_max * q
  let R₂ := ((u_max - u_rem) * n) / ((u_rem + 1) * q) + 1
  [armWindow n R₁ q, spliceWindow n R₁ R₂ q]

/-- Exact round duration of `spliceBatchRules n u_max u_rem q`. -/
theorem totalWindowLen_spliceBatchRules (n u_max u_rem q : ℕ) [NeZero n] :
    totalWindowLen (spliceBatchRules n u_max u_rem q) =
      16 * u_max * q + (((u_max - u_rem) * n) / ((u_rem + 1) * q) + 1) := by
  simp [spliceBatchRules, armWindow, spliceWindow]

private lemma nodup_snd_of_splicedPairs {n : ℕ} {L out : List (Fin n)} {q : ℕ} {armed : List ℕ}
    {slice₂ : List (Fin n × Fin n)} (harm_nd : armed.Nodup) :
    ((splicedPairs L out q armed slice₂).map Prod.snd).Nodup := by
  let spliced := splicedPairs L out q armed slice₂
  obtain ⟨hfst_nd, hall⟩ := splicedPairs_inv L out q armed slice₂
  rw [List.nodup_iff_injective_getElem]
  intro a b heq
  have ha : a.1 < spliced.length := by simpa [spliced] using a.2
  have hb : b.1 < spliced.length := by simpa [spliced] using b.2
  simp only [List.getElem_map] at heq
  obtain ⟨ka, hka, _, ha1, ha2, _⟩ := hall spliced[a.1] (List.getElem_mem ha)
  obtain ⟨kb, hkb, _, hb1, hb2, _⟩ := hall spliced[b.1] (List.getElem_mem hb)
  have hk_eq : ka = kb :=
    (List.Nodup.getElem_inj_iff harm_nd).mp (ha2.symm.trans (heq.trans hb2))
  have hfst_eq : (spliced.map Prod.fst)[a.1]'(by simp [ha]) =
      (spliced.map Prod.fst)[b.1]'(by simp [hb]) := by
    simp only [List.getElem_map]; rw [ha1, hb1, hk_eq]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hfst_nd).mp hfst_eq)

private lemma hasPathOrderGe_of_splicedPairs {n T₁ T₂ R₁ R₂ : ℕ} [NeZero n]
    (hT₂ : T₂ = T₁ + R₁) {hist₂ : Fin (T₂ + R₂) → Fin n × Fin n} {q m_target : ℕ}
    (hL_start : m_target ≤ (longestPathList (semiRandomGraphOfHist
      (hist₂ ∘ Fin.castLE (by rw [hT₂]; exact Nat.le_add_right_of_le (Nat.le_add_right T₁ R₁) :
        T₁ ≤ T₂ + R₂)))).length +
      (splicedPairs
        (longestPathList (semiRandomGraphOfHist
          (hist₂ ∘ Fin.castLE (by rw [hT₂]; exact Nat.le_add_right_of_le (Nat.le_add_right T₁ R₁) :
            T₁ ≤ T₂ + R₂))))
        (outList n (longestPathList (semiRandomGraphOfHist
          (hist₂ ∘ Fin.castLE (by rw [hT₂]; exact Nat.le_add_right_of_le (Nat.le_add_right T₁ R₁) :
            T₁ ≤ T₂ + R₂)))))
        q
        (armedBlocks
          (longestPathList (semiRandomGraphOfHist
            (hist₂ ∘ Fin.castLE (by
              rw [hT₂]; exact Nat.le_add_right_of_le (Nat.le_add_right T₁ R₁) : T₁ ≤ T₂ + R₂))))
          (outList n (longestPathList (semiRandomGraphOfHist
            (hist₂ ∘ Fin.castLE (by
              rw [hT₂]; exact Nat.le_add_right_of_le (Nat.le_add_right T₁ R₁) : T₁ ≤ T₂ + R₂)))))
          q (histSlice hist₂ T₁ R₁ (by rw [hT₂]; exact Nat.le_add_right _ _)))
        (histSlice hist₂ T₂ R₂ le_rfl)).length) :
    hasPathOrderGe m_target (semiRandomGraphOfHist hist₂) := by
  subst hT₂
  classical
  set G₀ := semiRandomGraphOfHist (hist₂ ∘ Fin.castLE (by omega : T₁ ≤ T₁ + R₁ + R₂))
  set H := semiRandomGraphOfHist hist₂
  set L := longestPathList G₀; set out := outList n L
  set slice₁ := histSlice hist₂ T₁ R₁ (by omega)
  set slice₂ := histSlice hist₂ (T₁ + R₁) R₂ le_rfl
  set armed := armedBlocks L out q slice₁
  set spliced := splicedPairs L out q armed slice₂
  have hL : IsPathList G₀ L := isPathList_longestPathList G₀
  have hGH : G₀ ≤ H :=
    (semiRandomGraphOfHist_castLE_isSpanningSubgraph (by omega : T₁ ≤ T₁ + R₁ + R₂) hist₂).le
  obtain ⟨harm_nd, _, harm_all⟩ := armedBlocks_inv L out q slice₁
  obtain ⟨hfst_nd, hspl_all⟩ := splicedPairs_inv L out q armed slice₂
  have hsnd_nd : (spliced.map Prod.snd).Nodup := nodup_snd_of_splicedPairs harm_nd
  let splice : Fin (L.length / 3) → Option (Fin n) := fun j ↦
    match spliced.find? (fun p ↦ decide (p.2 = j.1)) with
    | some p => out[p.1]?
    | none => none
  have hpair_eq : ∀ {p₁ p₂ : ℕ × ℕ}, p₁ ∈ spliced → p₂ ∈ spliced → p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ h1
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
    have heq : (spliced.map Prod.fst)[i₁]'(by simp [hi₁]) =
        (spliced.map Prod.fst)[i₂]'(by simp [hi₂]) := by simpa using h1
    have hi_eq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hfst_nd).mp heq
    subst hi_eq; rfl
  have hout_fn : ∀ (j : Fin (L.length / 3)) (z : Fin n), splice j = some z → z ∉ L := by
    intro j z hsz; dsimp only [splice] at hsz
    cases hfind : spliced.find? (fun p ↦ decide (p.2 = j.1)) with
    | none => simp [hfind] at hsz
    | some p =>
      rw [hfind] at hsz; dsimp only at hsz; exact mem_outList_iff.mp (List.mem_of_getElem? hsz)
  have hinj_fn : ∀ (j₁ j₂ : Fin (L.length / 3)) (z : Fin n),
      splice j₁ = some z → splice j₂ = some z → j₁ = j₂ := by
    intro j₁ j₂ z hs₁ hs₂; dsimp only [splice] at hs₁ hs₂
    cases hf₁ : spliced.find? (fun p ↦ decide (p.2 = j₁.1)) with
    | none => simp [hf₁] at hs₁
    | some p₁ =>
      cases hf₂ : spliced.find? (fun p ↦ decide (p.2 = j₂.1)) with
      | none => simp [hf₂] at hs₂
      | some p₂ =>
        rw [hf₁] at hs₁; rw [hf₂] at hs₂; dsimp only at hs₁ hs₂
        have hp₁_mem := List.mem_of_find?_eq_some hf₁
        have hp₂_mem := List.mem_of_find?_eq_some hf₂
        have hp₁_snd : p₁.2 = j₁.1 := of_decide_eq_true (List.find?_some (p := fun p : ℕ × ℕ ↦
          decide (p.2 = j₁.1)) hf₁)
        have hp₂_snd : p₂.2 = j₂.1 := of_decide_eq_true (List.find?_some (p := fun p : ℕ × ℕ ↦
          decide (p.2 = j₂.1)) hf₂)
        obtain ⟨_, _, hp₁_lt, _⟩ := hspl_all p₁ hp₁_mem
        obtain ⟨_, _, hp₂_lt, _⟩ := hspl_all p₂ hp₂_mem
        rw [List.getElem?_eq_getElem hp₁_lt, Option.some.injEq] at hs₁
        rw [List.getElem?_eq_getElem hp₂_lt, Option.some.injEq] at hs₂
        have hi_eq : p₁.1 = p₂.1 :=
          (List.Nodup.getElem_inj_iff (nodup_outList n L)).mp (hs₁.trans hs₂.symm)
        exact Fin.ext (hp₁_snd.symm.trans
          ((congrArg Prod.snd (hpair_eq hp₁_mem hp₂_mem hi_eq)).trans hp₂_snd))
  have hlink_fn : ∀ (j : Fin (L.length / 3)) (z : Fin n), splice j = some z →
      (∃ e, H.IsLink e L[3 * j.1 + 1] z) ∧
        ((∃ e, H.IsLink e L[3 * j.1] z) ∨ (∃ e, H.IsLink e L[3 * j.1 + 2] z)) := by
    intro j z hsz; dsimp only [splice] at hsz
    cases hf : spliced.find? (fun p ↦ decide (p.2 = j.1)) with
    | none => simp [hf] at hsz
    | some p =>
      rw [hf] at hsz; dsimp only at hsz
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_snd : p.2 = j.1 := of_decide_eq_true (List.find?_some (p := fun p : ℕ × ℕ ↦
        decide (p.2 = j.1)) hf)
      obtain ⟨k, hk, hp_lt, hp1, hp2, uv₂, huv₂, hu₂_side, hu₂_out⟩ := hspl_all p hp_mem
      obtain ⟨_, uv₁, huv₁, hu₁_mid, hu₁_out⟩ := harm_all k hk
      have hz_eq : out[p.1] = z := by
        rwa [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hsz
      have huv₁_2 : uv₁.2 = z := by
        rw [← hp1, List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hu₁_out
        exact hu₁_out.symm.trans hz_eq
      have huv₁_1 : uv₁.1 = L[3 * j.1 + 1]'(by omega) := by
        rw [← hp2, hp_snd, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hu₁_mid
        exact hu₁_mid.symm
      obtain ⟨e₁, _, _, he₁⟩ := exists_isLink_of_mem_histSlice huv₁
      rw [huv₁_1, huv₁_2] at he₁
      have huv₂_2 : uv₂.2 = z := by
        rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hu₂_out
        exact hu₂_out.symm.trans hz_eq
      obtain ⟨e₂, _, _, he₂⟩ := exists_isLink_of_mem_histSlice huv₂
      rw [huv₂_2] at he₂
      refine ⟨⟨e₁, he₁⟩, ?_⟩
      rcases hu₂_side with hleft | hright
      · rw [hp_snd, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hleft
        exact Or.inl ⟨e₂, hleft ▸ he₂⟩
      · rw [hp_snd, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hright
        exact Or.inr ⟨e₂, hright ▸ he₂⟩
  obtain ⟨hpath_H, hlen_H⟩ := hL.spliceBlocks hGH splice hout_fn hinj_fn hlink_fn
  have hcard_ge : spliced.length ≤
      (Finset.univ.filter fun j : Fin (L.length / 3) ↦ (splice j).isSome).card := by
    let toBlk : Fin spliced.length → Fin (L.length / 3) := fun idx ↦
      ⟨spliced[idx.1].2, by
        obtain ⟨k, hk, _, _, hp2, _⟩ := hspl_all spliced[idx.1] (List.getElem_mem _)
        rw [hp2]; exact (harm_all k hk).1⟩
    have hinj_blk : Function.Injective toBlk := fun a b hab ↦ by
      have hsnd_eq : (spliced.map Prod.snd)[a.1]'(by simp) =
          (spliced.map Prod.snd)[b.1]'(by simp) := by
        simpa [toBlk] using congrArg Fin.val hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hsnd_nd).mp hsnd_eq)
    have hsub : Finset.univ.image toBlk ⊆
        Finset.univ.filter fun j : Fin (L.length / 3) ↦ (splice j).isSome := by
      intro j hj; obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [splice]
      have hex : ∃ p ∈ spliced, decide (p.2 = (toBlk idx).1) = true :=
        ⟨spliced[idx.1], List.getElem_mem _, by simp [toBlk]⟩
      obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      rw [hp_find]; dsimp only
      obtain ⟨_, _, hp_lt, _⟩ := hspl_all p (List.mem_of_find?_eq_some hp_find)
      rw [List.getElem?_eq_getElem hp_lt]; rfl
    calc spliced.length = (Finset.univ : Finset (Fin spliced.length)).card := by simp
      _ = (Finset.univ.image toBlk).card := (Finset.card_image_of_injective _ hinj_blk).symm
      _ ≤ _ := Finset.card_le_card hsub
  rw [hasPathOrderGe_iff_exists_isPathList]
  exact ⟨spliceBlocksList H L splice, hpath_H, by omega⟩

/-- Probability transition guarantee for `spliceBatchRules n u_max u_rem q`: reduces vertex
deficit from `u_max` to `u_rem` with failure probability at most `2 exp(-(u_max - u_rem) / 4)`. -/
theorem prob_spliceBatch_transition {n k : ℕ} [NeZero n] [NeZero k]
    {u_max u_rem q : ℕ} (hq : 1 ≤ q) (hu_lt : u_rem < u_max) (hu_le : u_max ≤ n / 20)
    (huq : u_max * q ≤ n / 8) (hn : 20 ≤ n) (t₁ : ℕ) (ws₁ ws₂ : List (WindowRule n))
    (S₁ : SemiRandomStrategy n k) :
    let ws := ws₁ ++ spliceBatchRules n u_max u_rem q ++ ws₂
    let S := schedCont t₁ ws S₁
    let T₁ := t₁ + totalWindowLen ws₁
    let T₃ := T₁ + totalWindowLen (spliceBatchRules n u_max u_rem q)
    (S.historyPMF T₁).toMeasure.real
        {hist₀ | hasPathOrderGe (n - u_max) (semiRandomGraphOfHist hist₀)} -
      2 * Real.exp (-((u_max - u_rem : ℕ) : ℝ) / 4) ≤
      (S.historyPMF T₃).toMeasure.real
        {hist₂ | hasPathOrderGe (n - u_rem) (semiRandomGraphOfHist hist₂)} := by
  classical
  dsimp only
  let R₁ := 16 * u_max * q
  let R₂ := ((u_max - u_rem) * n) / ((u_rem + 1) * q) + 1
  let w₁ := armWindow n R₁ q; let w₂ := spliceWindow n R₁ R₂ q
  let T₁ := t₁ + totalWindowLen ws₁
  let Start₁ : (Fin T₁ → Fin n × Fin n) → Prop :=
    fun hist₀ ↦ hasPathOrderGe (n - u_max) (semiRandomGraphOfHist hist₀)
  let Mid : (Fin (T₁ + R₁) → Fin n × Fin n) → Prop := fun hist₁ ↦
    let G₀ := semiRandomGraphOfHist (hist₁ ∘ Fin.castLE (Nat.le_add_right T₁ R₁))
    let L := longestPathList G₀; let out := outList n L
    hasPathOrderGe (n - u_rem) G₀ ∨
      (hasPathOrderGe (n - u_max) G₀ ∧
        (armedBlocks L out q (histSlice hist₁ T₁ R₁ le_rfl)).length = out.length * q)
  let M₁ := u_max * q
  let Phi₁ : ∀ s : ℕ, s ≤ w₁.len → (Fin (T₁ + s) → Fin n × Fin n) → ℕ := fun s _ hist ↦
    let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ s))
    let L := longestPathList G₀; let out := outList n L
    if hasPathOrderGe (n - u_rem) G₀ then M₁
    else (u_max - out.length) * q + (armedBlocks L out q (histSlice hist T₁ s le_rfl)).length
  let GoodU₁ : ∀ s : ℕ, s < w₁.len → (Fin (T₁ + s) → Fin n × Fin n) → Finset (Fin n) :=
    fun s _ hist ↦
      let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ s))
      let L := longestPathList G₀
      let armed := armedBlocks L (outList n L) q (histSlice hist T₁ s le_rfl)
      (Finset.univ.filter fun j : Fin (L.length / 3) ↦ j.1 ∉ armed).image
        fun j ↦ L[3 * j.1 + 1]'(by omega)
  have hwin₁ := prob_schedWindow (k := k) t₁ ws₁ (w₂ :: ws₂) w₁ S₁
    Start₁ Mid Phi₁ GoodU₁ M₁ (p := 1 / 8) (ε := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by
      dsimp only [w₁, armWindow, R₁, M₁]
      have hsub : ((u_max * q - 1 : ℕ) : ℝ) ≤ ((u_max * q : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      push_cast at hsub ⊢; linarith)
    (fun s hs hist u _ ↦ by
      dsimp only [Phi₁]; rw [snoc_comp_castLE (Nat.le_add_right T₁ s)]
      split_ifs with hdone
      · exact le_rfl
      · rw [histSlice_snoc, armedBlocks_snoc]
        exact Nat.add_le_add_left (length_armStep_ge _ _ _ _ _) _)
    (fun s hs hist u hst hlt hu ↦ by
      dsimp only [Phi₁] at hlt ⊢; rw [snoc_comp_castLE (Nat.le_add_right T₁ s)]
      split_ifs at hlt with hdone
      · exact (Nat.lt_irrefl _ hlt).elim
      · simp only [hdone, ↓reduceIte]
        set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ s))
        set L := longestPathList G₀; set out := outList n L
        set slice₁ := histSlice hist T₁ s le_rfl; set armed := armedBlocks L out q slice₁
        have hlenL : n - u_max ≤ L.length := length_longestPathList_ge_of_hasPathOrderGe hst
        have hout_eq : out.length = n - L.length := length_outList (nodup_longestPathList G₀)
        have hout_le : out.length ≤ u_max := by omega
        have harm_lt : armed.length < out.length * q := by
          have : (u_max - out.length) * q + out.length * q = u_max * q := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hout_le]
          dsimp only [M₁] at hlt; omega
        have hdiv_lt : armed.length / q < out.length :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact harm_lt)
        have htar : armTarget out q armed = some out[armed.length / q] := by
          simp [armTarget, harm_lt, List.getElem?_eq_getElem hdiv_lt]
        have hact : w₁.act T₁ (T₁ + s) (Nat.le_add_right T₁ s) (by omega) hist u =
            out[armed.length / q] := by
          dsimp only [w₁, armWindow]
          rw [histSlice_congr hist _ _ rfl (Nat.add_sub_cancel_left T₁ s)]
          change (armTarget out q armed).getD 0 = _; rw [htar]; rfl
        obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp
          (findUnarmedMid_isSome_of_exists j.2 (Finset.mem_filter.mp hj_mem).2
            (List.getElem?_eq_getElem (by omega)))
        rw [hact, histSlice_snoc, armedBlocks_snoc]
        change _ ≤ (u_max - out.length) * q +
          (armStep L out q armed (L[3 * j.1 + 1], out[armed.length / q])).length
        dsimp only [armStep]; rw [htar, hj']; simp)
    (fun s hs hist hst hlt ↦ by
      dsimp only [Phi₁] at hlt; split_ifs at hlt with hdone
      · exact (Nat.lt_irrefl _ hlt).elim
      · set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ s))
        set L := longestPathList G₀
        set armed := armedBlocks L (outList n L) q (histSlice hist T₁ s le_rfl)
        have hlenL : n - u_max ≤ L.length := length_longestPathList_ge_of_hasPathOrderGe hst
        have harm_lt : armed.length < u_max * q := by dsimp only [M₁] at hlt; omega
        have hinj : Function.Injective (fun j : Fin (L.length / 3) ↦
            L[3 * j.1 + 1]'(by omega)) := fun j₁ j₂ heq ↦ Fin.ext (by
          have := (List.Nodup.getElem_inj_iff (nodup_longestPathList G₀)).mp heq; omega)
        have hcompl := card_filter_notMem_list (m := L.length / 3) armed
        have hnat : n ≤ 8 * (L.length / 3 - armed.length) := by omega
        have hreal : (n : ℝ) ≤ 8 * ((GoodU₁ s hs hist).card : ℝ) := by
          dsimp only [GoodU₁]; rw [Finset.card_image_of_injective _ hinj]
          exact_mod_cast hnat.trans (Nat.mul_le_mul_left 8 hcompl)
        linarith)
    (fun hist₁ hst hphi ↦ by
      dsimp only [Phi₁] at hphi; split_ifs at hphi with hdone
      · exact Or.inl hdone
      · refine Or.inr ⟨hst, ?_⟩
        set G₀ := semiRandomGraphOfHist (hist₁ ∘ Fin.castLE (Nat.le_add_right T₁ w₁.len))
        set L := longestPathList G₀; set out := outList n L
        have hlenL : n - u_max ≤ L.length := length_longestPathList_ge_of_hasPathOrderGe hst
        have hout_eq : out.length = n - L.length := length_outList (nodup_longestPathList G₀)
        have hout_le : out.length ≤ u_max := by omega
        obtain ⟨_, harm_le, _⟩ := armedBlocks_inv L out q (histSlice hist₁ T₁ w₁.len le_rfl)
        have : (u_max - out.length) * q + out.length * q = u_max * q := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hout_le]
        dsimp only [M₁] at hphi
        have heq_len : (armedBlocks L out q (histSlice hist₁ T₁ w₁.len le_rfl)).length =
            out.length * q := by omega
        exact heq_len)
  let T₂ := t₁ + totalWindowLen (ws₁ ++ [w₁])
  have hT₂_eq : T₂ = T₁ + R₁ := by
    dsimp only [T₂, T₁, w₁, armWindow]; simp [Nat.add_assoc]
  let M₂ := u_max - u_rem
  let p₂ : ℝ := (2 * ((u_rem + 1) * q : ℕ) : ℝ) / (n : ℝ)
  let ε₂ : ℝ := p₂ / 2
  have hp₂_pos : 0 < p₂ := by
    have : 0 < (u_rem + 1) * q := Nat.mul_pos (Nat.succ_pos _) hq
    dsimp only [p₂]; positivity
  have hp₂_le : p₂ ≤ 1 := by
    dsimp only [p₂]; rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]
    have : (u_rem + 1) * q ≤ u_max * q := Nat.mul_le_mul_right q (by omega)
    exact_mod_cast (by omega : 2 * ((u_rem + 1) * q) ≤ n)
  let Mid' : (Fin T₂ → Fin n × Fin n) → Prop := fun hist₁ ↦ Mid (hist₁ ∘ Fin.castLE hT₂_eq.ge)
  let Finish₂' : (Fin (T₂ + w₂.len) → Fin n × Fin n) → Prop :=
    fun hist₂ ↦ hasPathOrderGe (n - u_rem) (semiRandomGraphOfHist hist₂)
  let Phi₂ : ∀ s : ℕ, s ≤ w₂.len → (Fin (T₂ + s) → Fin n × Fin n) → ℕ := fun s _ hist ↦
    let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s))
    let L := longestPathList G₀; let out := outList n L
    let armed := armedBlocks L out q (histSlice hist T₁ R₁ (by omega))
    let spliced := splicedPairs L out q armed (histSlice hist T₂ s le_rfl)
    if hasPathOrderGe (n - u_rem) G₀ then M₂ else (u_max - out.length) + spliced.length
  let GoodU₂ : ∀ s : ℕ, s < w₂.len → (Fin (T₂ + s) → Fin n × Fin n) → Finset (Fin n) :=
    fun s _ hist ↦
      let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s))
      let L := longestPathList G₀; let out := outList n L
      let armed := armedBlocks L out q (histSlice hist T₁ R₁ (by omega))
      let spliced := splicedPairs L out q armed (histSlice hist T₂ s le_rfl)
      if harm_eq : armed.length = out.length * q ∧
          (∀ idx (hidx : idx < armed.length), armed[idx] < L.length / 3) then
        let unspl := Finset.univ.filter fun i : Fin out.length ↦ i.1 ∉ spliced.map Prod.fst
        (unspl ×ˢ (Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset Bool)).image
          fun irb ↦
            let idx := irb.1.1 * q + irb.2.1.1
            have hk : idx < armed.length := by
              rw [harm_eq.1]
              calc irb.1.1 * q + irb.2.1.1 < irb.1.1 * q + q := Nat.add_lt_add_left irb.2.1.2 _
                _ = (irb.1.1 + 1) * q := (Nat.succ_mul _ _).symm
                _ ≤ out.length * q := Nat.mul_le_mul_right q irb.1.2
            have hj : armed[idx] < L.length / 3 := harm_eq.2 idx hk
            if irb.2.2 then L[3 * armed[idx]]'(by omega) else L[3 * armed[idx] + 2]'(by omega)
      else ∅
  have hwin₂ := prob_schedWindow (k := k) t₁ (ws₁ ++ [w₁]) ws₂ w₂ S₁
    Mid' Finish₂' Phi₂ GoodU₂ M₂ (p := p₂) (ε := ε₂) hp₂_pos hp₂_le (by dsimp only [ε₂]; positivity)
    (fun _ ↦ by
      have hmul : (M₂ : ℝ) * (n : ℝ) ≤ (((u_rem + 1) * q : ℕ) : ℝ) * (w₂.len : ℝ) := by
        dsimp only [w₂, spliceWindow, R₂, M₂]
        exact_mod_cast le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.succ_pos _) hq))
      have hp_sub : p₂ - ε₂ = (((u_rem + 1) * q : ℕ) : ℝ) / (n : ℝ) := by dsimp only [p₂, ε₂]; ring
      rw [hp_sub, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
      have hsub : ((M₂ - 1 : ℕ) : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith)
    (fun s hs hist u _ ↦ by
      dsimp only [Phi₂]; rw [snoc_comp_castLE (by omega : T₁ ≤ T₂ + s),
        histSlice_snoc_prefix (by omega : T₁ + R₁ ≤ T₂ + s)]
      split_ifs with hdone
      · exact le_rfl
      · rw [histSlice_snoc, splicedPairs_snoc]
        exact Nat.add_le_add_left (length_spliceStep_ge _ _ _ _ _ _) _)
    (fun s hs hist u hst hlt hu ↦ by
      dsimp only [Phi₂] at hlt ⊢; rw [snoc_comp_castLE (by omega : T₁ ≤ T₂ + s),
        histSlice_snoc_prefix (by omega : T₁ + R₁ ≤ T₂ + s)]
      dsimp only [Mid', Mid] at hst
      have hmid_c : ((hist ∘ Fin.castLE (Nat.le_add_right T₂ s)) ∘ Fin.castLE hT₂_eq.ge) ∘
          Fin.castLE (Nat.le_add_right T₁ R₁) = hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s) := rfl
      have hsl : histSlice ((hist ∘ Fin.castLE (Nat.le_add_right T₂ s)) ∘ Fin.castLE hT₂_eq.ge)
          T₁ R₁ le_rfl = histSlice hist T₁ R₁ (by omega) := by
        rw [histSlice_castLE, histSlice_castLE]
      rw [hmid_c, hsl] at hst
      split_ifs at hlt with hdone
      · exact (Nat.lt_irrefl _ hlt).elim
      · simp only [hdone, ↓reduceIte]
        rcases hst with hdone' | ⟨_, harm_len⟩
        · exact (hdone hdone').elim
        set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s))
        set L := longestPathList G₀; set out := outList n L
        set slice₁ := histSlice hist T₁ R₁ (by omega); set armed := armedBlocks L out q slice₁
        set slice₂ := histSlice hist T₂ s le_rfl; set spliced := splicedPairs L out q armed slice₂
        obtain ⟨_, _, harm_all⟩ := armedBlocks_inv L out q slice₁
        have harm_cond : armed.length = out.length * q ∧
            (∀ idx (hidx : idx < armed.length), armed[idx] < L.length / 3) :=
          ⟨harm_len, fun idx hidx ↦ (harm_all idx hidx).1⟩
        dsimp only [GoodU₂] at hu
        split_ifs at hu with hcond_u
        · obtain ⟨⟨i, r, b⟩, hirb_mem, rfl⟩ := Finset.mem_image.mp hu
          have hi_not : i.1 ∉ spliced.map Prod.fst :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hirb_mem).1).2
          let k₀ := i.1 * q + r.1
          have hk₀ : k₀ < armed.length := by
            rw [harm_len]
            calc i.1 * q + r.1 < i.1 * q + q := Nat.add_lt_add_left r.2 _
              _ = (i.1 + 1) * q := (Nat.succ_mul _ _).symm
              _ ≤ out.length * q := Nat.mul_le_mul_right q i.2
          have hk₀_div : k₀ / q = i.1 := by
            dsimp only [k₀]
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, add_zero]
          have hj₀ : armed[k₀] < L.length / 3 := (harm_all k₀ hk₀).1
          let u_val := if b then L[3 * armed[k₀]]'(by omega) else L[3 * armed[k₀] + 2]'(by omega)
          have hu_get : L[3 * armed[k₀]]? = some u_val ∨ L[3 * armed[k₀] + 2]? = some u_val := by
            cases b <;> [exact Or.inr (List.getElem?_eq_getElem (by omega));
              exact Or.inl (List.getElem?_eq_getElem (by omega))]
          obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp
            (findOuterHit_isSome_of_exists hk₀ (hk₀_div ▸ hi_not) hu_get)
          obtain ⟨hk'_lt, _, _⟩ := findOuterHit_some_spec hk'
          have hk'_div_lt : k' / q < out.length :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have hact : w₂.act T₂ (T₂ + s) (Nat.le_add_right T₂ s) (by omega) hist u_val =
              out[k' / q] := by
            dsimp only [w₂, spliceWindow]
            split_ifs with hR₁
            · have hsub_T : T₂ - R₁ = T₁ := by omega
              have hcast_G : semiRandomGraphOfHist
                  (hist ∘ Fin.castLE (by omega : T₂ - R₁ ≤ T₂ + s)) = G₀ := by
                have haux : ∀ {a : ℕ} (ha : a = T₁) (hle : a ≤ T₂ + s),
                    semiRandomGraphOfHist (hist ∘ Fin.castLE hle) = G₀ := by
                  intro a ha _; subst ha; rfl
                exact haux hsub_T _
              have hL_eq : longestPathList (semiRandomGraphOfHist
                  (hist ∘ Fin.castLE (by omega : T₂ - R₁ ≤ T₂ + s))) = L := by rw [hcast_G]
              simp only [hL_eq]
              rw [histSlice_congr hist _ _ hsub_T rfl,
                histSlice_congr hist _ _ rfl (Nat.add_sub_cancel_left T₂ s)]
              change (spliceTarget L out q armed spliced u_val).getD 0 = _
              simp [spliceTarget, harm_len, show 0 < q by omega, hk',
                List.getElem?_eq_getElem hk'_div_lt]
            · exact absurd (by omega : R₁ ≤ T₂) hR₁
          rw [hact, histSlice_snoc, splicedPairs_snoc]
          change _ ≤ (u_max - out.length) +
            (spliceStep L out q armed spliced (u_val, out[k' / q])).length
          dsimp only [spliceStep]
          rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨harm_len, by omega⟩).elim, hk']
          dsimp only
          rw [List.getElem?_eq_getElem hk'_div_lt, List.getElem?_eq_getElem hk'_lt]; simp
        · exact (hcond_u harm_cond).elim)
    (fun s hs hist hst hlt ↦ by
      dsimp only [Phi₂] at hlt; dsimp only [Mid', Mid] at hst
      have hmid_c : ((hist ∘ Fin.castLE (Nat.le_add_right T₂ s)) ∘ Fin.castLE hT₂_eq.ge) ∘
          Fin.castLE (Nat.le_add_right T₁ R₁) = hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s) := rfl
      have hsl : histSlice ((hist ∘ Fin.castLE (Nat.le_add_right T₂ s)) ∘ Fin.castLE hT₂_eq.ge)
          T₁ R₁ le_rfl = histSlice hist T₁ R₁ (by omega) := by
        rw [histSlice_castLE, histSlice_castLE]
      rw [hmid_c, hsl] at hst
      split_ifs at hlt with hdone
      · exact (Nat.lt_irrefl _ hlt).elim
      · rcases hst with hdone' | ⟨_, harm_len⟩
        · exact (hdone hdone').elim
        set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₁ ≤ T₂ + s))
        set L := longestPathList G₀; set out := outList n L
        set slice₁ := histSlice hist T₁ R₁ (by omega); set armed := armedBlocks L out q slice₁
        set slice₂ := histSlice hist T₂ s le_rfl; set spliced := splicedPairs L out q armed slice₂
        obtain ⟨harm_nd, _, harm_all⟩ := armedBlocks_inv L out q slice₁
        have harm_cond : armed.length = out.length * q ∧
            (∀ idx (hidx : idx < armed.length), armed[idx] < L.length / 3) :=
          ⟨harm_len, fun idx hidx ↦ (harm_all idx hidx).1⟩
        have hndL := nodup_longestPathList G₀
        have hout_gt : u_rem < out.length := by
          by_contra hle; push Not at hle
          have := length_outList hndL
          have hge : n - u_rem ≤ maxPathLen G₀ := by rw [← length_longestPathList G₀]; omega
          exact hdone ((hasPathOrderGe_iff_le_maxPathLen G₀).mpr hge)
        have hspl_lt : spliced.length + u_rem + 1 ≤ out.length := by
          dsimp only [M₂] at hlt; omega
        let unspl := Finset.univ.filter fun i : Fin out.length ↦ i.1 ∉ spliced.map Prod.fst
        have hunspl_card : u_rem + 1 ≤ unspl.card := by
          have := card_filter_notMem_list (m := out.length) (spliced.map Prod.fst)
          dsimp only [unspl]; rw [List.length_map] at this; omega
        dsimp only [GoodU₂]; split_ifs with hcond_u
        · have hk_lt : ∀ (i : Fin out.length) (r : Fin q), i.1 * q + r.1 < armed.length := by
            intro i r; rw [harm_len]
            calc i.1 * q + r.1 < i.1 * q + q := Nat.add_lt_add_left r.2 _
              _ = (i.1 + 1) * q := (Nat.succ_mul _ _).symm
              _ ≤ out.length * q := Nat.mul_le_mul_right q i.2
          let outerFn : Fin out.length × Fin q × Bool → Fin n := fun irb ↦
            let idx := irb.1.1 * q + irb.2.1.1
            have hk : idx < armed.length := hk_lt irb.1 irb.2.1
            have hj : armed[idx] < L.length / 3 := (harm_all idx hk).1
            if irb.2.2 then L[3 * armed[idx]]'(by omega) else L[3 * armed[idx] + 2]'(by omega)
          have hinj : Function.Injective outerFn := fun ⟨i₁, r₁, b₁⟩ ⟨i₂, r₂, b₂⟩ heq ↦ by
            let k₁ := i₁.1 * q + r₁.1; let k₂ := i₂.1 * q + r₂.1
            have hk₁ : k₁ < armed.length := hk_lt i₁ r₁
            have hk₂ : k₂ < armed.length := hk_lt i₂ r₂
            have hj₁ : armed[k₁] < L.length / 3 := (harm_all k₁ hk₁).1
            have hj₂ : armed[k₂] < L.length / 3 := (harm_all k₂ hk₂).1
            have h3_1 : 3 * armed[k₁] + 2 < L.length := by omega
            have h3_2 : 3 * armed[k₂] + 2 < L.length := by omega
            have hidx_eq : (if b₁ then 3 * armed[k₁] else 3 * armed[k₁] + 2) =
                (if b₂ then 3 * armed[k₂] else 3 * armed[k₂] + 2) := by
              dsimp only [outerFn] at heq
              change (if b₁ then L[3 * armed[k₁]]'(by omega)
                  else L[3 * armed[k₁] + 2]'h3_1) =
                (if b₂ then L[3 * armed[k₂]]'(by omega)
                  else L[3 * armed[k₂] + 2]'h3_2) at heq
              cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq ⊢ <;>
                exact (List.Nodup.getElem_inj_iff hndL).mp heq
            have hb_eq : b₁ = b₂ := by
              cases b₁ <;> cases b₂
              · rfl
              · simp only [↓reduceIte, Bool.false_eq_true] at hidx_eq
                have hm := congrArg (· % 3) hidx_eq
                simp [Nat.add_mod] at hm
              · simp only [↓reduceIte, Bool.false_eq_true] at hidx_eq
                have hm := congrArg (· % 3) hidx_eq
                simp [Nat.add_mod] at hm
              · rfl
            subst hb_eq
            have hj_eq : armed[k₁] = armed[k₂] := by
              cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at hidx_eq <;> omega
            have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff harm_nd).mp hj_eq
            have hk₁_eq : k₁ = i₁.1 * q + r₁.1 := rfl
            have hk₂_eq : k₂ = i₂.1 * q + r₂.1 := rfl
            have h1 : k₁ / q = i₁.1 := by
              dsimp only [k₁]; rw [mul_comm, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt r₁.2, add_zero]
            have h2 : k₂ / q = i₂.1 := by
              dsimp only [k₂]; rw [mul_comm, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt r₂.2, add_zero]
            have hdiv : i₁.1 = i₂.1 := by rw [← h1, ← h2, hk_eq]
            have hr_eq : r₁.1 = r₂.1 := by rw [hk₁_eq, hk₂_eq, hdiv] at hk_eq; omega
            exact Prod.ext (Fin.ext hdiv) (Prod.ext (Fin.ext hr_eq) rfl)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
            Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_bool]
          have hcard_nat : 2 * ((u_rem + 1) * q) ≤ unspl.card * (q * 2) := by nlinarith
          have hp_mul : p₂ * (n : ℝ) = (2 * ((u_rem + 1) * q : ℕ) : ℝ) :=
            div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
          rw [hp_mul]; exact_mod_cast hcard_nat
        · exact (hcond_u harm_cond).elim)
    (fun hist₂ hst hphi ↦ by
      dsimp only [Phi₂] at hphi; dsimp only [Mid', Mid] at hst
      have hmid_c : ((hist₂ ∘ Fin.castLE (Nat.le_add_right T₂ w₂.len)) ∘ Fin.castLE hT₂_eq.ge) ∘
          Fin.castLE (Nat.le_add_right T₁ R₁) =
          hist₂ ∘ Fin.castLE (by omega : T₁ ≤ T₂ + w₂.len) := rfl
      rw [hmid_c] at hst
      split_ifs at hphi with hdone
      · exact hasPathOrderGe.mono
          (semiRandomGraphOfHist_castLE_isSpanningSubgraph (by omega) hist₂).le hdone
      · rcases hst with hdone' | ⟨hst_max, _⟩
        · exact (hdone hdone').elim
        set G₀ := semiRandomGraphOfHist (hist₂ ∘ Fin.castLE (by omega : T₁ ≤ T₂ + w₂.len))
        set L := longestPathList G₀; set out := outList n L
        have hlenL_ge : n - u_max ≤ L.length := length_longestPathList_ge_of_hasPathOrderGe hst_max
        have hout_eq : out.length = n - L.length := length_outList (nodup_longestPathList G₀)
        have hL_le : L.length ≤ n := by rw [length_longestPathList]; exact maxPathLen_le G₀
        have hout_le : out.length ≤ u_max := by omega
        have hlen_ge : n - u_rem ≤ L.length +
            (splicedPairs L out q (armedBlocks L out q (histSlice hist₂ T₁ R₁ (by omega)))
              (histSlice hist₂ T₂ w₂.len le_rfl)).length := by dsimp only [M₂] at hphi; omega
        exact hasPathOrderGe_of_splicedPairs hT₂_eq hlen_ge)
  have hws_eq1 : ws₁ ++ w₁ :: w₂ :: ws₂ = ws₁ ++ spliceBatchRules n u_max u_rem q ++ ws₂ := by
    simp [spliceBatchRules, w₁, w₂, R₁, R₂]
  have hws_eq2 : (ws₁ ++ [w₁]) ++ w₂ :: ws₂ = ws₁ ++ spliceBatchRules n u_max u_rem q ++ ws₂ := by
    simp [spliceBatchRules, w₁, w₂, R₁, R₂]
  rw [hws_eq1] at hwin₁; rw [hws_eq2] at hwin₂
  have hexp₁ : Real.exp (-(w₁.len : ℝ) * (1 / 16 : ℝ) ^ 2 / (2 * (1 / 8 : ℝ))) ≤
      Real.exp (-((u_max - u_rem : ℕ) : ℝ) / 4) := by
    refine Real.exp_le_exp.mpr ?_
    have h1r : ((u_max - u_rem : ℕ) : ℝ) ≤ ((u_max * q : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hq))
    dsimp only [w₁, armWindow, R₁]; push_cast at h1r ⊢
    have : -(16 * (u_max : ℝ) * (q : ℝ)) * (1 / 16 : ℝ) ^ 2 / (2 * (1 / 8 : ℝ)) =
        -((u_max : ℝ) * (q : ℝ)) / 4 := by ring
    linarith
  have hexp₂ : Real.exp (-(w₂.len : ℝ) * ε₂ ^ 2 / (2 * p₂)) ≤
      Real.exp (-((u_max - u_rem : ℕ) : ℝ) / 4) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul_real : ((u_max - u_rem : ℕ) : ℝ) * (n : ℝ) ≤
        (((u_rem + 1) * q : ℕ) : ℝ) * (w₂.len : ℝ) := by
      dsimp only [w₂, spliceWindow, R₂]
      exact_mod_cast le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.succ_pos _) hq))
    have heq_exp : -(w₂.len : ℝ) * ε₂ ^ 2 / (2 * p₂) =
        -((((u_rem + 1) * q : ℕ) : ℝ) * (w₂.len : ℝ)) / (4 * (n : ℝ)) := by
      dsimp only [ε₂, p₂]; have hp_ne : p₂ ≠ 0 := hp₂_pos.ne'
      field_simp [hp_ne, Nat.cast_ne_zero.mpr (NeZero.ne n)]; ring
    rw [heq_exp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let S := schedCont t₁ (ws₁ ++ spliceBatchRules n u_max u_rem q ++ ws₂) S₁
  have hmid_eq : (S.historyPMF T₂).toMeasure.real {hist₁ | Mid' hist₁} =
      (S.historyPMF (T₁ + w₁.len)).toMeasure.real {hist₁ | Mid hist₁} :=
    historyPMF_measureReal_preimage_castLE (le_of_eq hT₂_eq.symm) S {hist₁ | Mid hist₁}
  have hfin_eq : T₂ + w₂.len = T₁ + totalWindowLen (spliceBatchRules n u_max u_rem q) := by
    dsimp only [T₂, T₁, w₁, w₂, spliceBatchRules, armWindow, spliceWindow]; simp; omega
  have hfin_prob : (S.historyPMF (T₂ + w₂.len)).toMeasure.real {hist | Finish₂' hist} =
      (S.historyPMF (T₁ + totalWindowLen (spliceBatchRules n u_max u_rem q))).toMeasure.real
        {hist₂ | hasPathOrderGe (n - u_rem) (semiRandomGraphOfHist hist₂)} :=
    historyPMF_measureReal_eq_of_eq S (hasPathOrderGe (n - u_rem)) hfin_eq
  change (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real {hist₀ | Start₁ hist₀} -
      Real.exp (-(w₁.len : ℝ) * (1 / 16 : ℝ) ^ 2 / (2 * (1 / 8 : ℝ))) ≤
    (S.historyPMF (T₁ + w₁.len)).toMeasure.real {hist | Mid hist} at hwin₁
  change (S.historyPMF T₂).toMeasure.real {hist₀ | Mid' hist₀} -
      Real.exp (-(w₂.len : ℝ) * ε₂ ^ 2 / (2 * p₂)) ≤
    (S.historyPMF (T₂ + w₂.len)).toMeasure.real {hist | Finish₂' hist} at hwin₂
  rw [hmid_eq, hfin_prob] at hwin₂; linarith

end SplicingBatch

/-! ### Section 3: Fourth-Root Scale and Dyadic Halving Schedule -/

section DyadicSchedule

/-- Fourth root `n^{1/4}` used to bound dyadic stages, endgame batches, and cycle closing. -/
noncomputable def xFourth (n : ℕ) : ℝ := Real.sqrt (Real.sqrt (n : ℝ))

/-- Explicit defining equation of `xFourth`. -/
theorem xFourth_def (n : ℕ) : xFourth n = Real.sqrt (Real.sqrt (n : ℝ)) := (rfl)

/-- Nonnegativity of `xFourth n`. -/
theorem xFourth_nonneg (n : ℕ) : 0 ≤ xFourth n := Real.sqrt_nonneg _

/-- `(xFourth n)^2 = √n`. -/
theorem xFourth_sq (n : ℕ) : xFourth n ^ 2 = Real.sqrt (n : ℝ) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- `(xFourth n)^4 = n`. -/
theorem xFourth_pow_four (n : ℕ) : xFourth n ^ 4 = (n : ℝ) := by
  calc xFourth n ^ 4 = (xFourth n ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [xFourth_sq]
    _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)

/-- Upper bound `n ≤ 2 ^ (⌈xFourth n⌉₊ + 10)` bounding the required dyadic halving fuel. -/
theorem nat_le_two_pow_ceil_xFourth (n : ℕ) : n ≤ 2 ^ (⌈xFourth n⌉₊ + 10) := by
  have hpoly : ∀ m : ℕ, (m + 1) ^ 4 ≤ 2 ^ (m + 10) := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      rcases lt_or_ge m 6 with hm | hm
      · interval_cases m <;> norm_num
      · have hstep : ((m + 1 + 1) ^ 4 : ℕ) ≤ 2 * (m + 1) ^ 4 := by
          have h1 : (m + 1 + 1) ^ 4 = (m + 1) ^ 4 + 4 * (m + 1) ^ 3 +
              6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 := by ring
          have ha : 7 * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by
            calc 7 * (m + 1) ^ 3 ≤ (m + 1) * (m + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
              _ = (m + 1) ^ 4 := by ring
          have hb : 7 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
            calc 7 * (m + 1) ^ 2 ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
              _ = (m + 1) ^ 3 := by ring
          have hd : 7 * (m + 1) ≤ (m + 1) ^ 2 := by
            calc 7 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
              _ = (m + 1) ^ 2 := by ring
          omega
        calc (m + 1 + 1) ^ 4 ≤ 2 * (m + 1) ^ 4 := hstep
          _ ≤ 2 * 2 ^ (m + 10) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1 + 10) := by ring
  have hreal : (n : ℝ) ≤ ((2 ^ (⌈xFourth n⌉₊ + 10) : ℕ) : ℝ) := by
    have h1 : xFourth n ≤ (⌈xFourth n⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
    calc (n : ℝ) = xFourth n ^ 4 := (xFourth_pow_four n).symm
      _ ≤ (((⌈xFourth n⌉₊ + 1 : ℕ) : ℝ)) ^ 4 := by
          push_cast; exact pow_le_pow_left₀ (xFourth_nonneg n) h1 4
      _ ≤ ((2 ^ (⌈xFourth n⌉₊ + 10) : ℕ) : ℝ) := by exact_mod_cast hpoly ⌈xFourth n⌉₊
  exact_mod_cast hreal

/-- Target deficit threshold `⌈n^{1/4}⌉₊ + 2` at the end of dyadic halving. -/
noncomputable def rFour (n : ℕ) : ℕ := ⌈xFourth n⌉₊ + 2

/-- Explicit defining equation of `rFour`. -/
theorem rFour_def (n : ℕ) : rFour n = ⌈xFourth n⌉₊ + 2 := (rfl)

/-- Multiplicity parameter `⌈√n⌉₊ + 1` used in endgame splicing and cycle closing. -/
noncomputable def qEnd (n : ℕ) : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊ + 1

/-- Explicit defining equation of `qEnd`. -/
theorem qEnd_def (n : ℕ) : qEnd n = ⌈Real.sqrt (n : ℝ)⌉₊ + 1 := (rfl)

/-- Multiplicity parameter `max 1 ⌈√(n / (16 u))⌉₊` at dyadic stage with deficit `u`. -/
noncomputable def dyadicQ (n u : ℕ) : ℕ :=
  max 1 ⌈Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))⌉₊

/-- Explicit defining equation of `dyadicQ`. -/
theorem dyadicQ_def (n u : ℕ) :
    dyadicQ n u = max 1 ⌈Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))⌉₊ := (rfl)

/-- Parameter bounds and duration estimate for a single dyadic halving step `u ↦ u / 2`. -/
theorem dyadicQ_spec {n u : ℕ} [NeZero n] (hu0 : 0 < u) (hu : u ≤ n / 20) (hn : 20 ≤ n) :
    1 ≤ dyadicQ n u ∧ u * dyadicQ n u ≤ n / 8 ∧
      ((totalWindowLen (spliceBatchRules n u (u / 2) (dyadicQ n u)) : ℕ) : ℝ) ≤
        20 * Real.sqrt ((u : ℝ) * (n : ℝ)) + 1 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hun_nn : 0 ≤ (u : ℝ) * (n : ℝ) := by positivity
  have hu_real : 16 * (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 16 * u ≤ n by omega)
  have hsq_ge1 : 1 ≤ Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr hu_real)
  have hceil_ge1 : 1 ≤ ⌈Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have h1 := Nat.le_ceil (Real.sqrt ((n : ℝ) / (16 * (u : ℝ))))
      rw [h0, Nat.cast_zero] at h1; linarith
  have hq_eq : dyadicQ n u = ⌈Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))⌉₊ := max_eq_right hceil_ge1
  have hq_lo : Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) ≤ (dyadicQ n u : ℝ) := by
    rw [hq_eq]; exact Nat.le_ceil _
  have hq_hi : (dyadicQ n u : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) := by
    rw [hq_eq]
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / (16 * (u : ℝ))))
    linarith
  have hprod_id : (u : ℝ) * Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) =
      Real.sqrt ((u : ℝ) * (n : ℝ)) / 4 := by
    have hsq : ((u : ℝ) * Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))) ^ 2 =
        (Real.sqrt ((u : ℝ) * (n : ℝ)) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hun_nn]
      field_simp [hu_pos.ne']; ring
    have h1 : 0 ≤ (u : ℝ) * Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) := by positivity
    have h2 : 0 ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) / 4 := by positivity
    nlinarith
  have hsqrt_le_n : 4 * Real.sqrt ((u : ℝ) * (n : ℝ)) ≤ (n : ℝ) := by
    have hsq : (4 * Real.sqrt ((u : ℝ) * (n : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hun_nn]; nlinarith
    nlinarith
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have hnat : 8 * (u * dyadicQ n u) ≤ n := by
      exact_mod_cast (show (8 * (u * dyadicQ n u : ℕ) : ℝ) ≤ (n : ℝ) by
        push_cast; nlinarith [hq_hi, hprod_id, hsqrt_le_n])
    omega
  · rw [totalWindowLen_spliceBatchRules]
    have hdiv_le : ((u - u / 2) * n) / ((u / 2 + 1) * dyadicQ n u) ≤ n / dyadicQ n u := by
      have hsub_le : (u - u / 2) * n ≤ n * (u / 2 + 1) := by
        have hu_sub : u - u / 2 ≤ u / 2 + 1 := by omega
        calc (u - u / 2) * n ≤ (u / 2 + 1) * n := Nat.mul_le_mul_right n hu_sub
          _ = n * (u / 2 + 1) := Nat.mul_comm _ _
      exact (Nat.div_le_div_right hsub_le).trans_eq
        (by rw [mul_comm (u / 2 + 1)]; exact Nat.mul_div_mul_right n _ (by omega))
    have hndiv_real : ((n / dyadicQ n u : ℕ) : ℝ) ≤ 4 * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
      have h1 : ((n / dyadicQ n u : ℕ) : ℝ) ≤ (n : ℝ) / (dyadicQ n u : ℝ) := Nat.cast_div_le
      have h2 : (n : ℝ) / (dyadicQ n u : ℝ) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hq_lo
      have h3 : (n : ℝ) / Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) =
          4 * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
        rw [div_eq_iff (by linarith)]
        have hsq : (4 * Real.sqrt ((u : ℝ) * (n : ℝ)) * Real.sqrt ((n : ℝ) / (16 * (u : ℝ)))) ^ 2 =
            (n : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hun_nn, Real.sq_sqrt (by positivity)]
          field_simp [hu_pos.ne']; ring
        have hnn : 0 ≤ 4 * Real.sqrt ((u : ℝ) * (n : ℝ)) * Real.sqrt ((n : ℝ) / (16 * (u : ℝ))) :=
          by positivity
        nlinarith
      linarith
    have h1_le : ((16 * u * dyadicQ n u +
        (((u - u / 2) * n) / ((u / 2 + 1) * dyadicQ n u) + 1) : ℕ) : ℝ) ≤
        ((16 * u * dyadicQ n u : ℕ) : ℝ) + ((n / dyadicQ n u : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show 16 * u * dyadicQ n u +
        (((u - u / 2) * n) / ((u / 2 + 1) * dyadicQ n u) + 1) ≤
        16 * u * dyadicQ n u + n / dyadicQ n u + 1 by omega)
    have hR₁_le : ((16 * u * dyadicQ n u : ℕ) : ℝ) ≤ 8 * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
      push_cast; nlinarith [hq_hi, hprod_id]
    linarith [Real.sqrt_nonneg ((u : ℝ) * (n : ℝ))]

/-- Recursive dyadic halving schedule of `spliceBatchRules` reducing deficit `u` down to
`rFour n` within `fuel` steps. -/
noncomputable def dyadicSchedule (n : ℕ) [NeZero n] : ℕ → ℕ → List (WindowRule n)
  | 0, _ => []
  | fuel + 1, u =>
    if u ≤ rFour n then []
    else spliceBatchRules n u (u / 2) (dyadicQ n u) ++ dyadicSchedule n fuel (u / 2)

/-- Remaining vertex deficit after running `dyadicSchedule n fuel u`. -/
noncomputable def finalU (n : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | fuel + 1, u => if u ≤ rFour n then u else finalU n fuel (u / 2)

/-- Combined deficit, duration, and transition-probability guarantees for `dyadicSchedule`. -/
theorem dyadicSchedule_bounds {n k : ℕ} [NeZero n] [NeZero k] (hn : 20 ≤ n) :
    ∀ (fuel u : ℕ), u ≤ n / 20 →
      (u ≤ 2 ^ fuel → finalU n fuel u ≤ rFour n) ∧
      (totalWindowLen (dyadicSchedule n fuel u) : ℝ) ≤
        80 * Real.sqrt ((u : ℝ) * (n : ℝ)) + (fuel : ℝ) ∧
      ∀ (t₁ : ℕ) (ws₁ ws₂ : List (WindowRule n)) (S₁ : SemiRandomStrategy n k),
        let S := schedCont t₁ (ws₁ ++ dyadicSchedule n fuel u ++ ws₂) S₁
        (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real
            {hist₀ | hasPathOrderGe (n - u) (semiRandomGraphOfHist hist₀)} -
          (fuel : ℝ) * (2 * Real.exp (-xFourth n / 8)) ≤
          (S.historyPMF (t₁ + totalWindowLen (ws₁ ++ dyadicSchedule n fuel u))).toMeasure.real
            {hist | hasPathOrderGe (n - finalU n fuel u) (semiRandomGraphOfHist hist)}
  | 0, u, _ => by
    have hdy : dyadicSchedule n 0 u = [] := rfl
    have hfin : finalU n 0 u = u := rfl
    refine ⟨fun hu ↦ ?_, ?_, fun t₁ ws₁ ws₂ S₁ ↦ ?_⟩
    · rw [hfin]; dsimp only [rFour]; omega
    · rw [hdy, totalWindowLen_nil, Nat.cast_zero]; positivity
    · dsimp only; rw [hdy, hfin]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hlen_eq : t₁ + totalWindowLen ws₁ = t₁ + totalWindowLen (ws₁ ++ []) := by simp
      exact (historyPMF_measureReal_eq_of_eq
        (schedCont t₁ (ws₁ ++ [] ++ ws₂) S₁) (hasPathOrderGe (n - u)) hlen_eq).le
  | fuel + 1, u, hu => by
    by_cases hbase : u ≤ rFour n
    · have hdy : dyadicSchedule n (fuel + 1) u = [] := by simp [dyadicSchedule, hbase]
      have hfin : finalU n (fuel + 1) u = u := by simp [finalU, hbase]
      refine ⟨fun _ ↦ by rw [hfin]; exact hbase, ?_, fun t₁ ws₁ ws₂ S₁ ↦ ?_⟩
      · rw [hdy, totalWindowLen_nil, Nat.cast_zero]; positivity
      · dsimp only; rw [hdy, hfin]
        have hlen_eq : t₁ + totalWindowLen ws₁ = t₁ + totalWindowLen (ws₁ ++ []) := by simp
        rw [historyPMF_measureReal_eq_of_eq
          (schedCont t₁ (ws₁ ++ [] ++ ws₂) S₁) (hasPathOrderGe (n - u)) hlen_eq]
        have hnn : 0 ≤ ((fuel + 1 : ℕ) : ℝ) * (2 * Real.exp (-xFourth n / 8)) := by positivity
        linarith
    · push Not at hbase
      have hdy : dyadicSchedule n (fuel + 1) u =
          spliceBatchRules n u (u / 2) (dyadicQ n u) ++ dyadicSchedule n fuel (u / 2) := by
        simp [dyadicSchedule, Nat.not_le.mpr hbase]
      have hfin : finalU n (fuel + 1) u = finalU n fuel (u / 2) := by
        simp [finalU, Nat.not_le.mpr hbase]
      obtain ⟨hq1, huq, hlen_step⟩ := dyadicQ_spec (by omega) hu hn
      obtain ⟨ih_u, ih_len, ih_prob⟩ := dyadicSchedule_bounds (k := k) hn fuel (u / 2) (by omega)
      refine ⟨fun hu2 ↦ ?_, ?_, fun t₁ ws₁ ws₂ S₁ ↦ ?_⟩
      · rw [hfin]; exact ih_u (by omega)
      · rw [hdy, totalWindowLen_append, Nat.cast_add]
        have hhalf : Real.sqrt (((u / 2 : ℕ) : ℝ) * (n : ℝ)) ≤
            Real.sqrt ((u : ℝ) * (n : ℝ)) / Real.sqrt 2 := by
          have h1 : ((u / 2 : ℕ) : ℝ) * (n : ℝ) ≤ ((u : ℝ) * (n : ℝ)) / 2 := by
            have : ((u / 2 : ℕ) : ℝ) ≤ (u : ℝ) / 2 := by
              rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self u 2
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
          calc Real.sqrt (((u / 2 : ℕ) : ℝ) * (n : ℝ))
              ≤ Real.sqrt (((u : ℝ) * (n : ℝ)) / 2) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt ((u : ℝ) * (n : ℝ)) / Real.sqrt 2 := Real.sqrt_div (by positivity) 2
        have h80 : 20 + 80 / Real.sqrt 2 ≤ (80 : ℝ) := by
          have hs2 : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hdiv : 80 / Real.sqrt 2 ≤ (60 : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        have h80' : 20 * Real.sqrt ((u : ℝ) * (n : ℝ)) +
            80 * (Real.sqrt ((u : ℝ) * (n : ℝ)) / Real.sqrt 2) ≤
            80 * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_right h80 (Real.sqrt_nonneg ((u : ℝ) * (n : ℝ)))
          have heq : (20 + 80 / Real.sqrt 2) * Real.sqrt ((u : ℝ) * (n : ℝ)) =
              20 * Real.sqrt ((u : ℝ) * (n : ℝ)) +
                80 * (Real.sqrt ((u : ℝ) * (n : ℝ)) / Real.sqrt 2) := by ring
          linarith
        push_cast; linarith
      · dsimp only; rw [hdy, hfin]
        have hws_assoc : ws₁ ++ (spliceBatchRules n u (u / 2) (dyadicQ n u) ++
            dyadicSchedule n fuel (u / 2)) ++ ws₂ =
            (ws₁ ++ spliceBatchRules n u (u / 2) (dyadicQ n u)) ++
              dyadicSchedule n fuel (u / 2) ++ ws₂ := by simp [List.append_assoc]
        have hb1 := prob_spliceBatch_transition (k := k) (u_max := u) (u_rem := u / 2)
          hq1 (by omega) hu huq hn t₁ ws₁ (dyadicSchedule n fuel (u / 2) ++ ws₂) S₁
        have hb2 := ih_prob t₁ (ws₁ ++ spliceBatchRules n u (u / 2) (dyadicQ n u)) ws₂ S₁
        dsimp only at hb1 hb2
        rw [← hws_assoc] at hb2
        have hws1_eq : ws₁ ++ spliceBatchRules n u (u / 2) (dyadicQ n u) ++
            (dyadicSchedule n fuel (u / 2) ++ ws₂) =
            ws₁ ++ (spliceBatchRules n u (u / 2) (dyadicQ n u) ++
              dyadicSchedule n fuel (u / 2)) ++ ws₂ := by simp [List.append_assoc]
        rw [hws1_eq] at hb1
        have hexp_step : 2 * Real.exp (-((u - u / 2 : ℕ) : ℝ) / 4) ≤
            2 * Real.exp (-xFourth n / 8) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hdiff : xFourth n ≤ 2 * ((u - u / 2 : ℕ) : ℝ) := by
            have h1 : xFourth n ≤ (⌈xFourth n⌉₊ : ℝ) := Nat.le_ceil _
            have h2r : ((⌈xFourth n⌉₊ + 2 : ℕ) : ℝ) ≤ ((2 * (u - u / 2) : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by dsimp only [rFour] at hbase; omega)
            push_cast at h2r; linarith
          linarith
        let S := schedCont t₁ (ws₁ ++ (spliceBatchRules n u (u / 2) (dyadicQ n u) ++
          dyadicSchedule n fuel (u / 2)) ++ ws₂) S₁
        have h_end_eq : t₁ + totalWindowLen ((ws₁ ++ spliceBatchRules n u (u / 2) (dyadicQ n u)) ++
              dyadicSchedule n fuel (u / 2)) =
            t₁ + totalWindowLen (ws₁ ++ (spliceBatchRules n u (u / 2) (dyadicQ n u) ++
              dyadicSchedule n fuel (u / 2))) := by
          simp only [totalWindowLen_append]; omega
        have h_mid_eq : t₁ + totalWindowLen (ws₁ ++ spliceBatchRules n u (u / 2) (dyadicQ n u)) =
            t₁ + totalWindowLen ws₁ +
              totalWindowLen (spliceBatchRules n u (u / 2) (dyadicQ n u)) := by
          simp only [totalWindowLen_append]; omega
        rw [historyPMF_measureReal_eq_of_eq S (hasPathOrderGe (n - finalU n fuel (u / 2)))
            h_end_eq,
          historyPMF_measureReal_eq_of_eq S (hasPathOrderGe (n - u / 2)) h_mid_eq] at hb2
        push_cast; linarith

end DyadicSchedule

end Papers.arxiv_2302_13330
