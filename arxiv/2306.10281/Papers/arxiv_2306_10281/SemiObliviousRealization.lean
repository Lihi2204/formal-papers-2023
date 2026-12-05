module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.SemiObliviousDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A Permutation Invariance and Phase-2 Uniform Realization

This module proves under standard Lean axioms the permutation invariance of adaptive histories and
continuations (Appendix A of *Approximate Model Counting: Is SAT Oracle More Powerful than NP
Oracle?*, `arXiv:2306.10281v1`), Phase-2 uniform permutation realization of semi-oblivious policies,
and shared `PMF` and `StepTrace` helper lemmas.

## Main declarations

- `Papers.arxiv_2306_10281.exists_perm_fixing_history_mapping_query`, `permuteDetCounter`,
  `prependQueryDetCounter`, `avgContinuationError_eq_of_same_seen_and_atom_card`: Appendix A.
- `Papers.arxiv_2306_10281.SemiObliviousPolicy.runTracePrefix_eq_avg_det`,
  `Papers.arxiv_2306_10281.SemiObliviousPolicy.errorProb_eq_avg_det`: Phase-2 realization.

## Source correspondence

Appendix A (`coreadaptive.tex:39-75`) and Phase-2 realization (`core-adaptive.tex:104-121`) of
*Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Common `PMF`, `Finset`, and `StepTrace` Helpers -/

section Helpers

/-- Uniform probability mass function on a nonempty `Fintype`. -/
noncomputable def unifFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformFinsetPMF (Finset.univ : Finset α) Finset.univ_nonempty

/-- Definitional unfolding of `unifFintypePMF`. -/
lemma unifFintypePMF_def (α : Type*) [Fintype α] [Nonempty α] :
    unifFintypePMF α = uniformFinsetPMF (Finset.univ : Finset α) Finset.univ_nonempty := by rfl

/-- Pointwise mass of `unifFintypePMF`. -/
lemma unifFintypePMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    unifFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [unifFintypePMF, uniformFinsetPMF_apply, ite_eq_left (Finset.mem_univ a), Finset.card_univ]

private lemma pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a, p a ≠ 0 → f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  exact tsum_congr fun a ↦ by by_cases ha : p a = 0 <;> simp [ha, h]

/-- Outer-measure expansion for `PMF.bind`. -/
lemma pmf_bind_toOuterMeasure {α β : Type*} (p : PMF α) (q : α → PMF β) (S : Set β) :
    (p.bind q).toOuterMeasure S = ∑' a, p a * (q a).toOuterMeasure S := by
  classical
  simp only [PMF.toOuterMeasure_apply]
  refine (tsum_congr fun b ↦ ?_).trans (tsum_comm.trans (tsum_congr fun a ↦ ENNReal.tsum_mul_left))
  by_cases hb : b ∈ S <;> simp [PMF.bind_apply, hb]

/-- Expectation-style sum expansion for `PMF.bind`. -/
lemma pmf_bind_tsum_mul {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (p.bind q) b * f b = ∑' a, p a * ∑' b, q a b * f b := by
  simp only [PMF.bind_apply]
  refine (tsum_congr fun b ↦ ?_).trans (tsum_comm.trans (tsum_congr fun a ↦ ENNReal.tsum_mul_left))
  rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun a ↦ mul_assoc _ _ _

/-- Expectation-style sum expansion for `PMF.map`. -/
lemma pmf_map_tsum_mul {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' b, (p.map g) b * f b = ∑' a, p a * f (g a) := by
  change ∑' b, (p.bind fun a ↦ PMF.pure (g a)) b * f b = _
  rw [pmf_bind_tsum_mul]
  refine tsum_congr fun a ↦ congr_arg _ ?_
  exact (tsum_eq_single (g a) fun b' hb' ↦ by simp [PMF.pure_apply, hb']).trans (by simp)

/-- Any `PMF` supported on a nonempty `Finset` with constant value on it equals
`uniformFinsetPMF`. -/
lemma pmf_eq_uniformFinsetPMF_of_const {α : Type*} (p : PMF α) (F : Finset α)
    (hF : F.Nonempty) (hzero : ∀ x ∉ F, p x = 0)
    (hconst : ∀ x₁ ∈ F, ∀ x₂ ∈ F, p x₁ = p x₂) :
    p = uniformFinsetPMF F hF := by
  ext x; rw [uniformFinsetPMF_apply]
  by_cases hx : x ∈ F
  · rw [ite_eq_left hx]
    have hsum : (F.card : ℝ≥0∞) * p x = 1 := by
      calc (F.card : ℝ≥0∞) * p x = ∑ _y ∈ F, p x := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ y ∈ F, p y := Finset.sum_congr rfl fun y hy ↦ hconst x hx y hy
        _ = ∑' y, p y := (tsum_eq_sum fun y hy ↦ hzero y hy).symm
        _ = 1 := p.tsum_coe
    rw [← one_mul (p x), ← ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hF.card_pos.ne')
      (ENNReal.natCast_ne_top _), mul_assoc, hsum, mul_one]
  · rw [ite_eq_right hx, hzero x hx]

/-- Composition law for `permuteSet`. -/
lemma permuteSet_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n → Bool))
    (S : Finset (Fin n → Bool)) :
    permuteSet (σ.trans τ) S = permuteSet τ (permuteSet σ S) := by
  ext x; simp only [mem_permuteSet_iff, Equiv.symm_trans_apply]

/-- A swap of elements both inside or both outside `S` fixes `S`. -/
lemma permuteSet_swap_eq {n : ℕ} {u v : Fin n → Bool} {S : Finset (Fin n → Bool)}
    (huv : u ∈ S ↔ v ∈ S) : permuteSet (Equiv.swap u v) S = S := by
  ext z; rw [mem_permuteSet_iff, Equiv.symm_swap]
  by_cases h1 : z = u
  · subst h1; simp [Equiv.swap_apply_left, huv]
  · by_cases h2 : z = v
    · subst h2; simp [Equiv.swap_apply_right, huv]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Permuting the empty set gives the empty set. -/
lemma permuteSet_empty {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    permuteSet σ ∅ = ∅ := by
  ext x; simp [mem_permuteSet_iff]

/-- Pointwise mass comparison for pushforwards under a bijection `e`. -/
lemma unifFintypePMF_map_const {α : Type*} [Fintype α] [Nonempty α]
    {β : Type*} (f : α → β) {x₁ x₂ : β} (e : α ≃ α)
    (h : ∀ a, f a = x₁ ↔ f (e a) = x₂) :
    (unifFintypePMF α).map f x₁ = (unifFintypePMF α).map f x₂ := by
  classical
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  rw [unifFintypePMF_apply, unifFintypePMF_apply]
  by_cases ha : f a = x₁
  · rw [ite_eq_left ha.symm, ite_eq_left ((h a).mp ha).symm]
  · rw [ite_eq_right fun h1 ↦ ha h1.symm, ite_eq_right fun h2 ↦ ha ((h a).mpr h2.symm)]

/-- Re-sampling one coordinate `k` preserves the uniform `PMF` on dependent functions. -/
lemma unifFintypePMF_pi_update {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)] (k : α) :
    unifFintypePMF (∀ a, β a) =
      (unifFintypePMF (∀ a, β a)).bind fun f ↦
        (unifFintypePMF (β k)).map fun v ↦ Function.update f k v := by
  classical
  ext g; rw [unifFintypePMF_apply, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ f : ∀ a, β a,
      ((unifFintypePMF (β k)).map fun v ↦ Function.update f k v) g =
        if ∀ a ≠ k, f a = g a then (Fintype.card (β k) : ℝ≥0∞)⁻¹ else 0 := by
    intro f; rw [PMF.map_apply, tsum_fintype]
    by_cases hf : ∀ a ≠ k, f a = g a
    · rw [ite_eq_left hf, Finset.sum_eq_single (g k), unifFintypePMF_apply]
      · refine ite_eq_left (funext fun a ↦ ?_)
        by_cases ha : a = k
        · rw [ha, Function.update_self]
        · rw [Function.update_of_ne ha, hf a ha]
      · intro v _ hv; exact ite_eq_right fun hEq ↦ hv (by simpa using (congr_fun hEq k).symm)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hf]
      exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun hEq ↦ hf fun a ha ↦ by
        simpa [Function.update_of_ne ha] using (congr_fun hEq a).symm
  simp only [unifFintypePMF_apply, hinner, mul_ite, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  let S := (Finset.univ : Finset (∀ a, β a)).filter fun f ↦ ∀ a ≠ k, f a = g a
  have hS_card : S.card = Fintype.card (β k) := by
    refine Finset.card_bij (fun f _ ↦ f k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ hEq; funext a; by_cases ha : a = k
      · subst ha; exact hEq
      · exact ((Finset.mem_filter.mp hf₁).2 a ha).trans ((Finset.mem_filter.mp hf₂).2 a ha).symm
    · intro v _; exact ⟨Function.update g k v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun a ha ↦ Function.update_of_ne ha v g⟩, Function.update_self k v g⟩
  rw [hS_card, mul_comm (Fintype.card (β k) : ℝ≥0∞), mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]

/-- Iterated `takePrefix` collapses to the shorter prefix. -/
lemma takePrefix_takePrefix {α : Type*} {m j k : ℕ} (f : Fin m → α)
    (hj : j ≤ k) (hk : k ≤ m) :
    takePrefix (takePrefix f k hk) j hj = takePrefix f j (le_trans hj hk) := by
  funext r; simp [takePrefix_apply]

/-- Taking a prefix of `Fin.init f` agrees with taking a prefix of `f`. -/
lemma takePrefix_init {α : Type*} {m j : ℕ} (f : Fin (m + 1) → α) (hj : j ≤ m) :
    takePrefix (Fin.init f) j hj = takePrefix f j (Nat.le_succ_of_le hj) := by
  funext r; simp [takePrefix_apply, Fin.init]

/-- `Fin.init f` equals `takePrefix f m (Nat.le_succ m)`. -/
lemma init_eq_takePrefix {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) :
    Fin.init f = takePrefix f m (Nat.le_succ m) := by
  funext r; simp [takePrefix_apply, Fin.init]; rfl

/-- Equality characterization for `Fin.snoc`. -/
lemma fin_snoc_eq_iff {α : Type*} {i : ℕ} (f₁ : Fin i → α) (x₁ : α)
    (f₂ : Fin i → α) (x₂ : α) :
    (Fin.snoc f₁ x₁ : Fin (i + 1) → α) = Fin.snoc f₂ x₂ ↔ f₁ = f₂ ∧ x₁ = x₂ := by
  refine ⟨fun h ↦ ⟨funext fun r ↦ ?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congr_fun h r.castSucc
  · simpa using congr_fun h (Fin.last i)

/-- Equivariance of `takeSmallestPerm` under conjugation by a permutation `τ`. -/
lemma takeSmallestPerm_conj {n : ℕ} (τ π : Equiv.Perm (Fin n → Bool))
    (B : Finset (Fin n → Bool)) (k : ℕ) :
    takeSmallestPerm (τ.symm.trans π) (permuteSet τ B) k =
      permuteSet τ (takeSmallestPerm π B k) := by
  ext z; rw [mem_permuteSet_iff, takeSmallestPerm_def, takeSmallestPerm_def,
    Finset.mem_filter, Finset.mem_filter, mem_permuteSet_iff]
  refine and_congr_right fun _ ↦ iff_of_eq (congr_arg (· < k)
    (Finset.card_bij (fun y _ ↦ τ.symm y) ?_ (fun _ _ _ _ h ↦ τ.symm.injective h) ?_))
  · intro y hy; obtain ⟨hyB, hlt⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨mem_permuteSet_iff.mp hyB, by simpa using hlt⟩
  · intro y hy; obtain ⟨hyB, hlt⟩ := Finset.mem_filter.mp hy
    exact ⟨τ y, Finset.mem_filter.mpr ⟨by simpa [mem_permuteSet_iff] using hyB,
      by simpa [Equiv.trans_apply] using hlt⟩, Equiv.symm_apply_apply τ y⟩

/-- Canonical sample root properties for arbitrary traces `tr : StepTrace n i`. -/
lemma canonSampleRoot_trace_props {n i : ℕ} (tr : StepTrace n i) :
    (∀ m : Fin i, canonSampleRoot (configPrefix tr) m = none ↔ tr.2 m = none) ∧
    (∀ m j : Fin i, canonSampleRoot (configPrefix tr) m = some j →
      j.val ≤ m.val ∧ tr.2 j = tr.2 m ∧ tr.2 j ≠ none ∧
      ∀ r : Fin i, r < j → tr.2 r ≠ tr.2 j) ∧
    (∀ r m : Fin i, canonSampleRoot (configPrefix tr) r = canonSampleRoot (configPrefix tr) m ↔
      tr.2 r = tr.2 m) := by
  have h1 : ∀ m : Fin i, canonSampleRoot (configPrefix tr) m = none ↔ tr.2 m = none := fun m ↦ by
    rw [canonSampleRoot_def, configPrefix_def]; dsimp only
    cases hm : tr.2 m with
    | none => rw [stepConfigOfSample_none]; simp
    | some x =>
      by_cases hx : x ∈ seenSet (takePrefix tr.2 m.val (Nat.le_of_lt m.isLt))
      · obtain ⟨j, _, _, hsc⟩ := stepConfigOfSample_some_of_mem _ _ hx; rw [hsc]; simp
      · rw [stepConfigOfSample_some_of_notMem _ _ hx]; simp
  have h2 : ∀ m j : Fin i, canonSampleRoot (configPrefix tr) m = some j →
      j.val ≤ m.val ∧ tr.2 j = tr.2 m ∧ tr.2 j ≠ none ∧
      ∀ r : Fin i, r < j → tr.2 r ≠ tr.2 j := fun m j hmj ↦ by
    rw [canonSampleRoot_def, configPrefix_def] at hmj; dsimp only at hmj
    cases hm : tr.2 m with
    | none => rw [hm, stepConfigOfSample_none] at hmj; simp at hmj
    | some x =>
      rw [hm] at hmj
      by_cases hx : x ∈ seenSet (takePrefix tr.2 m.val (Nat.le_of_lt m.isLt))
      · obtain ⟨j₀, hj₀_eq, hj₀_min, hsc⟩ := stepConfigOfSample_some_of_mem _ _ hx
        rw [hsc, Option.some.injEq] at hmj; subst hmj
        have hj₀_tr : tr.2 ⟨j₀.val, lt_trans j₀.isLt m.isLt⟩ = some x := by
          simpa [takePrefix_apply] using hj₀_eq
        refine ⟨Nat.le_of_lt j₀.isLt, hj₀_tr, by simp [hj₀_tr], fun r hr ↦ ?_⟩
        have hne := hj₀_min ⟨r.val, lt_trans hr j₀.isLt⟩ hr
        simp only [takePrefix_apply] at hne; rwa [hj₀_tr]
      · rw [stepConfigOfSample_some_of_notMem _ _ hx, Option.some.injEq] at hmj; subst hmj
        exact ⟨le_rfl, hm, by simp [hm], fun r hr heq ↦
          hx (mem_seenSet_iff.mpr ⟨⟨r.val, hr⟩, by simpa [takePrefix_apply] using heq.trans hm⟩)⟩
  refine ⟨h1, h2, fun r m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · cases hr : canonSampleRoot (configPrefix tr) r with
    | none => rw [(h1 r).mp hr, (h1 m).mp (h.symm.trans hr)]
    | some j => rw [← (h2 r j hr).2.1, ← (h2 m j (h.symm.trans hr)).2.1]
  · cases hr : canonSampleRoot (configPrefix tr) r with
    | none =>
      cases hm : canonSampleRoot (configPrefix tr) m with
      | none => rfl
      | some j =>
        exact absurd ((h2 m j hm).2.1.trans (h.symm.trans ((h1 r).mp hr))) (h2 m j hm).2.2.1
    | some j₁ =>
      cases hm : canonSampleRoot (configPrefix tr) m with
      | none =>
        exact absurd ((h2 r j₁ hr).2.1.trans (h.trans ((h1 m).mp hm))) (h2 r j₁ hr).2.2.1
      | some j₂ =>
        obtain ⟨_, hj₁_eq, _, hj₁_min⟩ := h2 r j₁ hr
        obtain ⟨_, hj₂_eq, _, hj₂_min⟩ := h2 m j₂ hm
        have heq12 := hj₁_eq.trans (h.trans hj₂_eq.symm)
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact absurd heq12 (hj₂_min j₁ hlt)
        · rfl
        · exact absurd heq12.symm (hj₁_min j₂ hgt)

/-- Permutes a step trace `(A, s)` componentwise by `σ`. -/
def permuteTrace {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (tr : StepTrace n i) : StepTrace n i :=
  (fun t ↦ permuteSet σ (tr.1 t), fun t ↦ (tr.2 t).map σ)

/-- Definitional unfolding of `permuteTrace`. -/
lemma permuteTrace_def {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (tr : StepTrace n i) :
    permuteTrace σ tr = (fun t ↦ permuteSet σ (tr.1 t), fun t ↦ (tr.2 t).map σ) := by rfl

/-- First coordinate of `permuteTrace`. -/
@[simp]
lemma permuteTrace_fst {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (tr : StepTrace n i)
    (t : Fin i) : (permuteTrace σ tr).1 t = permuteSet σ (tr.1 t) := by rfl

/-- Second coordinate of `permuteTrace`. -/
@[simp]
lemma permuteTrace_snd {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (tr : StepTrace n i)
    (t : Fin i) : (permuteTrace σ tr).2 t = (tr.2 t).map σ := by rfl

/-- Left inverse action of `σ.symm` on `permuteTrace σ tr`. -/
lemma permuteTrace_symm_apply {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (tr : StepTrace n i) : permuteTrace σ.symm (permuteTrace σ tr) = tr := by
  ext1 <;> funext t <;> [simp [permuteTrace]; (dsimp [permuteTrace]; cases tr.2 t <;> simp)]

/-- Right inverse action of `σ.symm` on `permuteTrace σ tr`. -/
lemma permuteTrace_apply_symm {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (tr : StepTrace n i) : permuteTrace σ (permuteTrace σ.symm tr) = tr := by
  ext1 <;> funext t <;> [simp [permuteTrace]; (dsimp [permuteTrace]; cases tr.2 t <;> simp)]

/-- Action of `σ` on `seenSet`. -/
lemma seenSet_permuteTrace {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (s : Fin i → Option (Fin n → Bool)) :
    seenSet (fun t ↦ (s t).map σ) = permuteSet σ (seenSet s) := by
  ext y; rw [mem_permuteSet_iff, mem_seenSet_iff, mem_seenSet_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, by simp [hj]⟩⟩
  cases hs : s j with
  | none => rw [hs] at hj; simp at hj
  | some x => rw [hs, Option.map_some, Option.some.injEq] at hj; subst hj; exact ⟨j, by simp [hs]⟩

/-- Action of `σ` on `atom`. -/
lemma atom_permuteTrace {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (A : Fin i → Finset (Fin n → Bool)) (b : Fin i → Bool) :
    atom (fun t ↦ permuteSet σ (A t)) b = permuteSet σ (atom A b) := by
  ext y; rw [mem_permuteSet_iff, mem_atom_iff, mem_atom_iff]
  exact forall_congr' fun j ↦ by simp [mem_permuteSet_iff]

/-- Invariance of `configPrefix` under `permuteTrace`. -/
lemma configPrefix_permuteTrace {n i : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (tr : StepTrace n i) : configPrefix (permuteTrace σ tr) = configPrefix tr := by
  funext t; rw [configPrefix_def, configPrefix_def]; dsimp only [permuteTrace]
  have hmem_map : ∀ (s : Fin t.val → Option (Fin n → Bool)) (x : Fin n → Bool),
      σ x ∈ seenSet (fun u ↦ (s u).map σ) ↔ x ∈ seenSet s := fun s x ↦ by
    rw [seenSet_permuteTrace, mem_permuteSet_iff, Equiv.symm_apply_apply]
  cases ha : tr.2 t with
  | none => rw [Option.map_none, stepConfigOfSample_none, stepConfigOfSample_none]
  | some x =>
    rw [Option.map_some]
    have hpre : (fun u : Fin t.val ↦ (takePrefix tr.2 t.val (Nat.le_of_lt t.isLt) u).map σ) =
        takePrefix (fun u ↦ (tr.2 u).map σ) t.val (Nat.le_of_lt t.isLt) := by
      funext u; simp [takePrefix_apply]
    by_cases hxS : x ∈ seenSet (takePrefix tr.2 t.val (Nat.le_of_lt t.isLt))
    · obtain ⟨j₁, hj₁_eq, hj₁_min, hsc₁⟩ := stepConfigOfSample_some_of_mem _ _
        (hpre ▸ (hmem_map _ x).mpr hxS)
      obtain ⟨j₂, hj₂_eq, hj₂_min, hsc₂⟩ := stepConfigOfSample_some_of_mem _ _ hxS
      rw [hsc₁, hsc₂]
      have h₁ : takePrefix tr.2 t.val (Nat.le_of_lt t.isLt) j₁ = some x := by
        simp only [takePrefix_apply] at hj₁_eq ⊢
        cases h : tr.2 ⟨j₁.val, Nat.lt_of_lt_of_le j₁.isLt (Nat.le_of_lt t.isLt)⟩ <;>
          simp_all [Option.map_some, σ.injective.eq_iff]
      have h₂ : takePrefix (fun u ↦ (tr.2 u).map σ) t.val
          (Nat.le_of_lt t.isLt) j₂ = some (σ x) := by
        simp only [takePrefix_apply] at hj₂_eq ⊢; rw [hj₂_eq, Option.map_some]
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact absurd h₁ (hj₂_min j₁ hlt)
      · rfl
      · exact absurd h₂ (hj₁_min j₂ hgt)
    · have hσxS : σ x ∉ seenSet
          (takePrefix (fun u ↦ (tr.2 u).map σ) t.val (Nat.le_of_lt t.isLt)) :=
        fun hm ↦ hxS ((hmem_map _ x).mp (hpre.symm ▸ hm))
      rw [stepConfigOfSample_some_of_notMem _ _ hσxS, stepConfigOfSample_some_of_notMem _ _ hxS]
      congr 1; funext j; simp [takePrefix_apply, mem_permuteSet_iff]

end Helpers

/-! ### Appendix A: Permutation and Adaptive Continuation Invariance (`coreadaptive.tex`) -/

section AppendixA

/-- Given a length-$i$ history $(A, s)$ and two query sets $Q, Q'$ having the same intersection
with `seenSet s` and the same intersection cardinality with every atom `atom A b`, there exists a
permutation $\sigma$ of `Fin n → Bool` fixing `seenSet s` pointwise, preserving every atom
`atom A b` and every historical query set `A j` setwise, preserving every sample `s j`, and
mapping $Q$ to $Q'$. -/
theorem exists_perm_fixing_history_mapping_query {n i : ℕ}
    (A : Fin i → Finset (Fin n → Bool)) (s : Fin i → Option (Fin n → Bool))
    (Q Q' : Finset (Fin n → Bool))
    (hseen : Q' ∩ seenSet s = Q ∩ seenSet s)
    (hatom : ∀ b : Fin i → Bool, (Q' ∩ atom A b).card = (Q ∩ atom A b).card) :
    ∃ σ : Equiv.Perm (Fin n → Bool),
      (∀ x ∈ seenSet s, σ x = x) ∧
      (∀ b : Fin i → Bool, permuteSet σ (atom A b) = atom A b) ∧
      (∀ j : Fin i, permuteSet σ (A j) = A j) ∧
      (∀ j : Fin i, (s j).map σ = s j) ∧
      permuteSet σ Q = Q' := by
  classical
  let S := seenSet s
  let B : (Fin i → Bool) → Finset (Fin n → Bool) := fun b ↦ atom A b \ S
  let sig : (Fin n → Bool) → (Fin i → Bool) := fun x j ↦ decide (x ∈ A j)
  have hmem_sig : ∀ x, x ∈ atom A (sig x) := fun _ ↦ mem_atom_iff.mpr fun _ ↦ rfl
  have hsig_of_mem : ∀ {b : Fin i → Bool} {x}, x ∈ atom A b → sig x = b :=
    fun hx ↦ funext (mem_atom_iff.mp hx)
  have hcard_inter : ∀ b : Fin i → Bool, (Q' ∩ B b).card = (Q ∩ B b).card := fun b ↦ by
    have hsplit : ∀ R : Finset (Fin n → Bool),
        (R ∩ atom A b).card = (R ∩ S ∩ atom A b).card + (R ∩ B b).card := fun R ↦ by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 := hsplit Q'; have h2 := hsplit Q
    rw [hatom b, show Q' ∩ S = Q ∩ S from hseen] at h1; omega
  have hcard_diff : ∀ b : Fin i → Bool, (B b \ Q').card = (B b \ Q).card := fun b ↦ by
    have h1 := Finset.card_sdiff_add_card_inter (B b) Q'
    have h2 := Finset.card_sdiff_add_card_inter (B b) Q
    rw [Finset.inter_comm (B b) Q', hcard_inter b] at h1; rw [Finset.inter_comm (B b) Q] at h2
    omega
  let e1 : ∀ b : Fin i → Bool, ↥(Q ∩ B b) ≃ ↥(Q' ∩ B b) := fun b ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hcard_inter b).symm)
  let e2 : ∀ b : Fin i → Bool, ↥(B b \ Q) ≃ ↥(B b \ Q') := fun b ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hcard_diff b).symm)
  let toFun : (Fin n → Bool) → (Fin n → Bool) := fun x ↦
    if hxS : x ∈ S then x
    else if hxQ : x ∈ Q then
      (e1 (sig x) ⟨x, Finset.mem_inter.mpr ⟨hxQ, Finset.mem_sdiff.mpr ⟨hmem_sig x, hxS⟩⟩⟩).1
    else
      (e2 (sig x) ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem_sig x, hxS⟩, hxQ⟩⟩).1
  have hS_iff : ∀ x, toFun x ∈ S ↔ x ∈ S := fun x ↦ by
    dsimp only [toFun]; split_ifs with hxS hxQ
    · exact iff_of_true hxS hxS
    · exact iff_of_false (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Subtype.coe_prop _)).2).2 hxS
    · exact iff_of_false (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1).2 hxS
  have hQ'_iff : ∀ x, toFun x ∈ Q' ↔ x ∈ Q := fun x ↦ by
    dsimp only [toFun]; split_ifs with hxS hxQ
    · simpa only [Finset.mem_inter, show x ∈ seenSet s from hxS, and_true, eq_iff_iff]
        using congr_arg (fun T : Finset (Fin n → Bool) ↦ x ∈ T) hseen
    · exact iff_of_true (Finset.mem_inter.mp (Subtype.coe_prop _)).1 hxQ
    · exact iff_of_false (Finset.mem_sdiff.mp (Subtype.coe_prop _)).2 hxQ
  have hsig_pres : ∀ x, sig (toFun x) = sig x := fun x ↦ by
    dsimp only [toFun]; split_ifs with hxS hxQ
    · rfl
    · exact hsig_of_mem (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Subtype.coe_prop _)).2).1
    · exact hsig_of_mem (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1).1
  have hinj : Function.Injective toFun := fun x₁ x₂ hEq ↦ by
    have hs12 : sig x₁ = sig x₂ := by rw [← hsig_pres x₁, ← hsig_pres x₂, hEq]
    have hS12 : x₁ ∈ S ↔ x₂ ∈ S := by rw [← hS_iff x₁, ← hS_iff x₂, hEq]
    have hQ12 : x₁ ∈ Q ↔ x₂ ∈ Q := by rw [← hQ'_iff x₁, ← hQ'_iff x₂, hEq]
    have hcoe : ∀ {P R : (Fin i → Bool) → Finset (Fin n → Bool)}
        (e : ∀ b, ↥(P b) ≃ ↥(R b))
        {b₁ b₂ : Fin i → Bool} (_ : b₁ = b₂) (z : ↥(P b₁)) (w : ↥(P b₂)),
        (e b₁ z).1 = (e b₂ w).1 → z.1 = w.1 := by
      rintro P R e b₁ _ rfl z w hzw
      exact congr_arg Subtype.val ((e b₁).injective (Subtype.ext hzw))
    by_cases hx₁S : x₁ ∈ S
    · dsimp only [toFun] at hEq; rwa [dite_eq_left hx₁S, dite_eq_left (hS12.mp hx₁S)] at hEq
    · have hx₂S : x₂ ∉ S := fun h ↦ hx₁S (hS12.mpr h)
      by_cases hx₁Q : x₁ ∈ Q
      · dsimp only [toFun] at hEq
        rw [dite_eq_right hx₁S, dite_eq_left hx₁Q,
          dite_eq_right hx₂S, dite_eq_left (hQ12.mp hx₁Q)] at hEq
        exact hcoe e1 hs12 _ _ hEq
      · dsimp only [toFun] at hEq
        rw [dite_eq_right hx₁S, dite_eq_right hx₁Q,
          dite_eq_right hx₂S, dite_eq_right fun h ↦ hx₁Q (hQ12.mpr h)] at hEq
        exact hcoe e2 hs12 _ _ hEq
  let σ : Equiv.Perm (Fin n → Bool) :=
    Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
  have hfixS : ∀ x ∈ S, σ x = x := fun x hx ↦ by
    change toFun x = x; simp only [toFun, dite_eq_left hx]
  have hσ_sig : ∀ y, sig (σ.symm y) = sig y := fun y ↦ by
    have h := hsig_pres (σ.symm y)
    have h' : toFun (σ.symm y) = y := Equiv.apply_symm_apply σ y
    rw [h'] at h; exact h.symm
  refine ⟨σ, hfixS, fun b ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · ext y; rw [mem_permuteSet_iff]
    have hA : ∀ x, x ∈ atom A b ↔ sig x = b := fun x ↦
      ⟨fun h ↦ funext (mem_atom_iff.mp h), fun h ↦ mem_atom_iff.mpr fun j ↦ congr_fun h j⟩
    rw [hA, hA, hσ_sig y]
  · ext y; rw [mem_permuteSet_iff]
    simpa only [sig, decide_eq_decide] using congr_fun (hσ_sig y) j
  · cases hsj : s j with
    | none => rfl
    | some x => simp [hfixS x (mem_seenSet_iff.mpr ⟨j, hsj⟩)]
  · ext y; rw [mem_permuteSet_iff]
    have h := hQ'_iff (σ.symm y)
    have h' : toFun (σ.symm y) = y := Equiv.apply_symm_apply σ y
    rw [h'] at h; exact h.symm

/-- Conjugates a deterministic $m$-query counter $D$ by a permutation $\sigma$ on `Fin n → Bool`,
mapping query formulas forward via $\sigma$ and oracle answers backward via $\sigma^{-1}$. -/
def permuteDetCounter {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) : DetQueryCounter n m where
  query t hist :=
    formulaOfSet (permuteSet σ (sol (D.query t fun r ↦ (hist r).map σ.symm)))
  output tr := D.output fun r ↦ (tr r).map σ.symm

/-- Definitional unfolding of `permuteDetCounter`. -/
lemma permuteDetCounter_def {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) :
    permuteDetCounter σ D =
      { query := fun t hist ↦
          formulaOfSet (permuteSet σ (sol (D.query t fun r ↦ (hist r).map σ.symm)))
        output := fun tr ↦ D.output fun r ↦ (tr r).map σ.symm } := by rfl

/-- Query function of `permuteDetCounter`. -/
@[simp]
lemma permuteDetCounter_query {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) (t : Fin m) (hist : Fin t.val → Option (Fin n → Bool)) :
    (permuteDetCounter σ D).query t hist =
      formulaOfSet (permuteSet σ (sol (D.query t fun r ↦ (hist r).map σ.symm))) := by rfl

/-- Output function of `permuteDetCounter`. -/
@[simp]
lemma permuteDetCounter_output {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) (tr : Fin m → Option (Fin n → Bool)) :
    (permuteDetCounter σ D).output tr = D.output fun r ↦ (tr r).map σ.symm := by rfl

/-- Prepends one initial oracle query `Q` before running an adaptive continuation `cont` indexed
by the answer to `Q`. -/
def prependQueryDetCounter {n m : ℕ} (Q : Finset (Fin n → Bool))
    (cont : Option (Fin n → Bool) → DetQueryCounter n m) : DetQueryCounter n (m + 1) where
  query
    | ⟨0, _⟩, _ => formulaOfSet Q
    | ⟨t + 1, ht⟩, hist =>
      (cont (hist ⟨0, Nat.zero_lt_succ t⟩)).query ⟨t, Nat.lt_of_succ_lt_succ ht⟩
        fun r ↦ hist r.succ
  output tr := (cont (tr 0)).output fun r ↦ tr r.succ

/-- Definitional unfolding of `prependQueryDetCounter`. -/
lemma prependQueryDetCounter_def {n m : ℕ} (Q : Finset (Fin n → Bool))
    (cont : Option (Fin n → Bool) → DetQueryCounter n m) :
    prependQueryDetCounter Q cont =
      { query := fun t hist ↦
          match t, hist with
          | ⟨0, _⟩, _ => formulaOfSet Q
          | ⟨k + 1, hk⟩, hist =>
            (cont (hist ⟨0, Nat.zero_lt_succ k⟩)).query ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              fun r ↦ hist r.succ
        output := fun tr ↦ (cont (tr 0)).output fun r ↦ tr r.succ } := by rfl

private lemma runSatSamplePrefix_permuteDetCounter {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (j : ℕ) (hj : j ≤ m),
      (permuteDetCounter σ D).runSatSamplePrefix (formulaOfSet (permuteSet σ (sol φ))) j hj =
        (D.runSatSamplePrefix φ j hj).map fun tr r ↦ (tr r).map σ := by
  intro j hj; induction j with
  | zero =>
    rw [DetQueryCounter.runSatSamplePrefix_zero, DetQueryCounter.runSatSamplePrefix_zero,
      PMF.pure_map]
    congr 1; funext r; exact Fin.elim0 r
  | succ j ih =>
    rw [DetQueryCounter.runSatSamplePrefix_succ, DetQueryCounter.runSatSamplePrefix_succ,
      ih (Nat.le_of_succ_le hj), PMF.bind_map, PMF.map_bind]
    refine congr_arg (PMF.bind (D.runSatSamplePrefix φ j (Nat.le_of_succ_le hj)))
      (funext fun hist ↦ ?_)
    rw [PMF.map_comp]
    have hhist_symm : (fun r : Fin j ↦ ((hist r).map σ).map σ.symm) = hist :=
      funext fun r ↦ by cases hist r <;> simp
    have hsol_inf :
        sol ((formulaOfSet (permuteSet σ (sol φ))).inf
            ((permuteDetCounter σ D).query ⟨j, hj⟩ fun r ↦ (hist r).map σ)) =
          permuteSet σ (sol (φ.inf (D.query ⟨j, hj⟩ hist))) := by
      rw [permuteDetCounter_query, hhist_symm, sol_inf, sol_formulaOfSet, sol_formulaOfSet,
        sol_inf, permuteSet_inter]
    dsimp only [Function.comp_apply]
    rw [← satSampleOracle_permute σ hsol_inf, PMF.map_comp]
    congr 1; funext a r; refine Fin.lastCases ?_ (fun u ↦ ?_) r <;> simp

private lemma satSampleErrorProb_permuteDetCounter {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (D : DetQueryCounter n m) (ε : ℝ) (φ : BooleanCircuit.Formula (Fin n)) :
    (permuteDetCounter σ D).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ))) =
      D.satSampleErrorProb ε φ := by
  rw [DetQueryCounter.satSampleErrorProb_def, DetQueryCounter.satSampleErrorProb_def,
    DetQueryCounter.runSatSample_def, DetQueryCounter.runSatSample_def,
    DetQueryCounter.runSatSampleTrace_def, DetQueryCounter.runSatSampleTrace_def,
    runSatSamplePrefix_permuteDetCounter, PMF.map_comp, sol_formulaOfSet, card_permuteSet]
  have hout : ((permuteDetCounter σ D).output ∘ fun tr r ↦ (tr r).map σ) = D.output :=
    funext fun tr ↦ by
      simp only [Function.comp_apply, permuteDetCounter_output]
      congr 1; funext r; cases tr r <;> simp
  rw [hout]

private lemma permuteDetCounter_prependQuery {n m : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {Q Q' : Finset (Fin n → Bool)} (hQ : permuteSet σ Q = Q')
    (cont : Option (Fin n → Bool) → DetQueryCounter n m) :
    permuteDetCounter σ (prependQueryDetCounter Q cont) =
      prependQueryDetCounter Q' (fun a ↦ permuteDetCounter σ (cont (a.map σ.symm))) := by
  cases m <;> change DetQueryCounter.mk _ _ = DetQueryCounter.mk _ _ <;> congr 1 <;>
    funext t hist <;> match t with
    | ⟨0, _⟩ => dsimp only [permuteDetCounter, prependQueryDetCounter]; rw [sol_formulaOfSet, hQ]
    | ⟨_ + 1, _⟩ => rfl

/-- Appendix A Claim (`coreadaptive.tex:49-56`): given a length-$i$ history $(A, s)$, if two
candidate next query sets $Q, Q'$ agree on `seenSet s` and have equal intersection sizes with
every atom `atom A b`, then for the history-fixing permutation $\sigma$ mapping $Q$ to $Q'$,
querying $Q'$ followed by the $\sigma$-conjugated continuation on the $\sigma$-relabeled formula has
the exact same error probability as querying $Q$ followed by `cont` on $\varphi$, and the same
uniform-relabeling average error over all permutations $\tau$. -/
theorem avgContinuationError_eq_of_same_seen_and_atom_card {n i m : ℕ}
    (A : Fin i → Finset (Fin n → Bool)) (s : Fin i → Option (Fin n → Bool))
    (Q Q' : Finset (Fin n → Bool))
    (hseen : Q' ∩ seenSet s = Q ∩ seenSet s)
    (hatom : ∀ b : Fin i → Bool, (Q' ∩ atom A b).card = (Q ∩ atom A b).card)
    (cont : Option (Fin n → Bool) → DetQueryCounter n m)
    (ε : ℝ) (φ : BooleanCircuit.Formula (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n → Bool),
      (∀ x ∈ seenSet s, σ x = x) ∧
      (∀ j : Fin i, permuteSet σ (A j) = A j) ∧
      (∀ j : Fin i, (s j).map σ = s j) ∧
      permuteSet σ Q = Q' ∧
      (prependQueryDetCounter Q'
        (fun a ↦ permuteDetCounter σ (cont (a.map σ.symm)))).satSampleErrorProb
          ε (formulaOfSet (permuteSet σ (sol φ))) =
        (prependQueryDetCounter Q cont).satSampleErrorProb ε φ ∧
      (∑ τ : Equiv.Perm (Fin n → Bool),
        (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
          (prependQueryDetCounter Q cont).satSampleErrorProb ε
            (formulaOfSet (permuteSet τ (sol φ)))) =
      (∑ τ : Equiv.Perm (Fin n → Bool),
        (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
          (prependQueryDetCounter Q'
            (fun a ↦ permuteDetCounter σ (cont (a.map σ.symm)))).satSampleErrorProb ε
            (formulaOfSet (permuteSet τ (sol φ)))) := by
  obtain ⟨σ, hfix, _, hA, hs, hQ⟩ :=
    exists_perm_fixing_history_mapping_query A s Q Q' hseen hatom
  have hcounter := permuteDetCounter_prependQuery σ hQ cont
  have hpoint : ∀ ψ : BooleanCircuit.Formula (Fin n),
      (prependQueryDetCounter Q'
        (fun a ↦ permuteDetCounter σ (cont (a.map σ.symm)))).satSampleErrorProb
          ε (formulaOfSet (permuteSet σ (sol ψ))) =
        (prependQueryDetCounter Q cont).satSampleErrorProb ε ψ := fun ψ ↦ by
    rw [← hcounter, satSampleErrorProb_permuteDetCounter]
  refine ⟨σ, hfix, hA, hs, hQ, hpoint φ, ?_⟩
  let ePerm : Equiv.Perm (Fin n → Bool) ≃ Equiv.Perm (Fin n → Bool) :=
    { toFun := fun τ ↦ τ.trans σ, invFun := fun τ ↦ τ.trans σ.symm
      left_inv := fun τ ↦ by ext x; simp, right_inv := fun τ ↦ by ext x; simp }
  refine Fintype.sum_equiv ePerm _ _ fun τ ↦ congr_arg _ ?_
  dsimp only [ePerm, Equiv.coe_fn_mk]; rw [permuteSet_trans]
  have hsol := hpoint (formulaOfSet (permuteSet τ (sol φ)))
  rw [sol_formulaOfSet] at hsol; exact hsol.symm

end AppendixA

/-! ### Phase-2 Uniform Permutation Realization -/

section UniformRealization

private lemma permuteSet_atom_sdiff {n i : ℕ} (τ : Equiv.Perm (Fin n → Bool))
    {A : Fin i → Finset (Fin n → Bool)} {s : Fin i → Option (Fin n → Bool)}
    (hfix : ∀ x ∈ seenSet s, τ x = x)
    (hatom : ∀ b : Fin i → Bool, permuteSet τ (atom A b) = atom A b) (b : Fin i → Bool) :
    permuteSet τ (atom A b \ seenSet s) = atom A b \ seenSet s := by
  ext y; rw [mem_permuteSet_iff, Finset.mem_sdiff, Finset.mem_sdiff]
  have ha : τ.symm y ∈ atom A b ↔ y ∈ atom A b := by
    simpa [mem_permuteSet_iff] using congr_arg (fun S ↦ y ∈ S) (hatom b)
  have hs : τ.symm y ∈ seenSet s ↔ y ∈ seenSet s :=
    ⟨fun hm ↦ by have h := hfix _ hm; rw [Equiv.apply_symm_apply] at h; rwa [h],
     fun hm ↦ by
       have h := congr_arg τ.symm (hfix y hm); rw [Equiv.symm_apply_apply] at h; rwa [← h]⟩
  rw [ha, hs]

private lemma unseenQuerySet_conj {n i : ℕ} (τ π : Equiv.Perm (Fin n → Bool))
    {A : Fin i → Finset (Fin n → Bool)} {s : Fin i → Option (Fin n → Bool)}
    (hfix : ∀ x ∈ seenSet s, τ x = x)
    (hatom : ∀ b : Fin i → Bool, permuteSet τ (atom A b) = atom A b)
    (k : (Fin i → Bool) → ℕ) :
    unseenQuerySet (τ.symm.trans π) A s k = permuteSet τ (unseenQuerySet π A s k) := by
  ext z; rw [mem_permuteSet_iff, unseenQuerySet_def, unseenQuerySet_def,
    Finset.mem_biUnion, Finset.mem_biUnion]
  refine exists_congr fun b ↦ ?_; simp only [Finset.mem_univ, true_and]
  have hconj := takeSmallestPerm_conj τ π (atom A b \ seenSet s) (k b)
  rw [permuteSet_atom_sdiff τ hfix hatom b] at hconj
  rw [hconj, mem_permuteSet_iff]

private lemma map_unifFintypePMF_unseenQuerySet {n i : ℕ}
    (A : Fin i → Finset (Fin n → Bool)) (s : Fin i → Option (Fin n → Bool))
    (k : (Fin i → Bool) → ℕ)
    (hk : ∀ b : Fin i → Bool, k b ≤ (atom A b \ seenSet s).card) :
    (unifFintypePMF (Equiv.Perm (Fin n → Bool))).map (fun π ↦ unseenQuerySet π A s k) =
      uniformFinsetPMF (candidateUnseenFamily A s k) (candidateUnseenFamily_nonempty hk) := by
  classical
  refine pmf_eq_uniformFinsetPMF_of_const _ _ (candidateUnseenFamily_nonempty hk) ?_ ?_
  · intro U hU; rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun π ↦ ite_eq_right fun hEq ↦ by
      subst hEq; exact hU (unseenQuerySet_mem_candidateUnseenFamily π hk)
  · intro U₁ hU₁ U₂ hU₂
    have h1 := mem_candidateUnseenFamily_iff.mp hU₁
    have h2 := mem_candidateUnseenFamily_iff.mp hU₂
    obtain ⟨τ, hfix, hτatom, _, _, hτU⟩ := exists_perm_fixing_history_mapping_query A s U₁ U₂
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp h1.1,
        Finset.disjoint_iff_inter_eq_empty.mp h2.1])
      (fun b ↦ by rw [h1.2 b, h2.2 b])
    let ePerm : Equiv.Perm (Fin n → Bool) ≃ Equiv.Perm (Fin n → Bool) :=
      { toFun := fun π ↦ τ.symm.trans π, invFun := fun π ↦ τ.trans π
        left_inv := fun π ↦ by ext x; simp, right_inv := fun π ↦ by ext x; simp }
    refine unifFintypePMF_map_const _ ePerm fun π ↦ ?_
    dsimp only [ePerm, Equiv.coe_fn_mk]
    rw [unseenQuerySet_conj τ π hfix hτatom k, ← hτU, eq_comm,
      show permuteSet τ (unseenQuerySet π A s k) = permuteSet τ U₁ ↔
        unseenQuerySet π A s k = U₁ from
        ⟨fun h ↦ by simpa using congr_arg (permuteSet τ.symm) h, fun h ↦ by rw [h]⟩, eq_comm]

private lemma detSemiOblivious_runTracePrefix_congr_lt {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) {perm₁ perm₂ : Fin q → Equiv.Perm (Fin n → Bool)} :
    ∀ (i : ℕ) (hi : i ≤ q),
      (∀ t : Fin q, t.val < i → perm₁ t = perm₂ t) →
      (DetSemiObliviousCounter.mk P perm₁).runTracePrefix φ i hi =
        (DetSemiObliviousCounter.mk P perm₂).runTracePrefix φ i hi := by
  intro i hi hagree; induction i with
  | zero =>
    rw [DetSemiObliviousCounter.runTracePrefix_zero, DetSemiObliviousCounter.runTracePrefix_zero]
  | succ i ih =>
    rw [DetSemiObliviousCounter.runTracePrefix_succ, DetSemiObliviousCounter.runTracePrefix_succ,
      ih (Nat.le_of_succ_le hi) fun t ht ↦ hagree t (Nat.lt_succ_of_lt ht)]
    congr 1; funext tr
    simp only [DetSemiObliviousCounter.stepQuerySet_def,
      DetSemiObliviousCounter.stepSelectedSet_def, DetSemiObliviousCounter.stepUnseenSet_def,
      hagree ⟨i, hi⟩ (Nat.lt_succ_self i)]

/-- Averaging the length-$i$ trace distribution of `(DetSemiObliviousCounter.mk P perm)` over a
uniformly random permutation sequence `perm : Fin q → Equiv.Perm (Fin n → Bool)` recovers
`P.runTracePrefix φ i hi`. -/
theorem SemiObliviousPolicy.runTracePrefix_eq_avg_det {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (i : ℕ) (hi : i ≤ q),
      (uniformFinsetPMF (Finset.univ : Finset (Fin q → Equiv.Perm (Fin n → Bool)))
          Finset.univ_nonempty).bind
          (fun perm ↦ (DetSemiObliviousCounter.mk P perm).runTracePrefix φ i hi) =
        P.runTracePrefix φ i hi := by
  intro i hi
  change (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind
    (fun perm ↦ (DetSemiObliviousCounter.mk P perm).runTracePrefix φ i hi) = P.runTracePrefix φ i hi
  induction i with
  | zero =>
    simp [SemiObliviousPolicy.runTracePrefix_zero, DetSemiObliviousCounter.runTracePrefix_zero]
  | succ i ih =>
    have hi_le : i ≤ q := Nat.le_of_succ_le hi
    let step (tr : StepTrace n i) (π : Equiv.Perm (Fin n → Bool)) : PMF (StepTrace n (i + 1)) :=
      let O := selectedSeenSet tr.2 (P.KChoice ⟨i, hi⟩ (configPrefix tr))
      let U := unseenQuerySet π tr.1 tr.2 (P.kChoice ⟨i, hi⟩ (configPrefix tr))
      (satSampleOracle φ (formulaOfSet (O ∪ U))).map fun ai ↦
        (Fin.snoc tr.1 (O ∪ U), Fin.snoc tr.2 ai)
    have hstep : (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind
          (fun perm ↦ (DetSemiObliviousCounter.mk P perm).runTracePrefix φ (i + 1) hi) =
        (P.runTracePrefix φ i hi_le).bind fun tr ↦
          (unifFintypePMF (Equiv.Perm (Fin n → Bool))).bind (step tr) := by
      conv_lhs =>
        rw [unifFintypePMF_pi_update (β := fun _ : Fin q ↦ Equiv.Perm (Fin n → Bool)) ⟨i, hi⟩]
      rw [PMF.bind_bind]
      have hbody : (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind (fun perm ↦
          (unifFintypePMF (Equiv.Perm (Fin n → Bool))).bind fun π ↦
            ((DetSemiObliviousCounter.mk P perm).runTracePrefix φ i hi_le).bind fun tr ↦
              step tr π) =
          (P.runTracePrefix φ i hi_le).bind fun tr ↦
            (unifFintypePMF (Equiv.Perm (Fin n → Bool))).bind (step tr) := by
        simp_rw [PMF.bind_comm (unifFintypePMF (Equiv.Perm (Fin n → Bool)))]
        rw [← ih hi_le, PMF.bind_bind]
      rw [← hbody]; refine congr_arg (PMF.bind _) (funext fun perm ↦ ?_)
      rw [PMF.bind_map]; refine congr_arg (PMF.bind _) (funext fun π ↦ ?_)
      dsimp only [Function.comp_apply]; rw [DetSemiObliviousCounter.runTracePrefix_succ]
      rw [detSemiOblivious_runTracePrefix_congr_lt P φ i hi_le fun t ht ↦
        Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt ht)) π perm]
      refine congr_arg (PMF.bind _) (funext fun tr ↦ ?_)
      simp only [step, DetSemiObliviousCounter.stepQuerySet_def,
        DetSemiObliviousCounter.stepSelectedSet_def,
        DetSemiObliviousCounter.stepUnseenSet_def, Function.update_self]
    rw [hstep, SemiObliviousPolicy.runTracePrefix_succ]
    refine pmf_bind_congr_support (P.runTracePrefix φ i hi_le) fun tr htr ↦ ?_
    rw [← ih hi_le, PMF.bind_apply] at htr
    obtain ⟨perm₀, hperm₀⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr htr)
    have hinv := (DetSemiObliviousCounter.runTracePrefix_support_invariant
      (DetSemiObliviousCounter.mk P perm₀) φ i hi_le tr (right_ne_zero_of_mul hperm₀)).2.2.2
    have hk : ∀ b : Fin i → Bool,
        P.kChoice ⟨i, hi⟩ (configPrefix tr) b ≤ (atom tr.1 b \ seenSet tr.2).card :=
      fun b ↦ hinv b ▸ P.kChoice_le ⟨i, hi⟩ (configPrefix tr) b
    dsimp only; rw [dite_eq_left (candidateUnseenFamily_nonempty hk),
      ← map_unifFintypePMF_unseenQuerySet tr.1 tr.2 _ hk, PMF.bind_map]; rfl

/-- Phase-2 uniform permutation realization (`coreadaptive.tex` / `core-adaptive.tex`): the error
probability of a `SemiObliviousPolicy` equals the average error probability of
`DetSemiObliviousCounter.mk P perm` over uniformly random `perm`. -/
theorem SemiObliviousPolicy.errorProb_eq_avg_det {n q : ℕ} (P : SemiObliviousPolicy n q)
    (ε : ℝ) (φ : BooleanCircuit.Formula (Fin n)) :
    P.errorProb ε φ =
      ∑ perm : Fin q → Equiv.Perm (Fin n → Bool),
        (Fintype.card (Fin q → Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
          (DetSemiObliviousCounter.mk P perm).errorProb ε φ := by
  have hrun : P.run φ = (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind
      fun perm ↦ (DetSemiObliviousCounter.mk P perm).run φ := by
    change P.run φ = (uniformFinsetPMF (Finset.univ : Finset (Fin q → Equiv.Perm (Fin n → Bool)))
        Finset.univ_nonempty).bind fun perm ↦ (DetSemiObliviousCounter.mk P perm).run φ
    rw [SemiObliviousPolicy.run_def, SemiObliviousPolicy.runTrace_def,
      ← P.runTracePrefix_eq_avg_det φ q le_rfl, PMF.map_bind]
    exact congr_arg (PMF.bind _) (funext fun perm ↦
      by rw [DetSemiObliviousCounter.run_def, DetSemiObliviousCounter.runTrace_def])
  rw [SemiObliviousPolicy.errorProb_def, hrun, pmf_bind_toOuterMeasure, tsum_fintype]
  exact Finset.sum_congr rfl fun perm _ ↦
    by rw [unifFintypePMF_apply, DetSemiObliviousCounter.errorProb_def]

end UniformRealization
end Papers.arxiv_2306_10281
end
