module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.Kernel
public import Papers.arxiv_2305_00246.Multinomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Type Branching Process, Expectation Kernel Identity, and Supercriticality

Formalization of Section 6 and the first half of Section 7 of Michel Dekking, Károly Simon,
Balázs Székely, and Nóra Szekeres, *The interior of randomly perturbed self-similar sets on the
line* (`arXiv:2305.00246`).

## Main declarations and source correspondence (`Papers.arxiv_2305_00246`)

- **Inverse & relative maps**: `iterInvMap`, `relIterMap`, `relIterInvMap`,
  `iterInvMap_append`, `iterMap_iterInvMap`, `iterInvMap_iterMap`, `iterInvMap_homogeneous`.
- **Branching sets & counts**: `wordPrefix`,
  `concatFinMap`, `landingBranchSet`, `landingBranchCount`, `survivingBranchSet`,
  `survivingBranchCount`, `survivingBranchCount_succ_succ`,
  `sum_survivingBranchCount_le_landingBranchCount_add`.
- **Subtree independence**: `preWords`, `postWords`, `preProbMeasure`, `postProbMeasure`,
  `splitSample`, `joinSample`, `preExtSample`, `postShiftSample`, `indepFun_root_shiftSample`,
  `indepFun_prefix_subtree`, `iIndepFun_shiftSample`, `measurePreserving_splitSample`,
  `measurePreserving_joinSample`, `measurePreserving_postShiftSample`, `iIndepFun_postShiftSample`.
- **Expectation identity**: `integral_survivingBranchCount_eq`.
- **Restricted bound & supercriticality**:
  `exists_eta_kernelOp_indicator_gt`, `iterate_indicator_ge_of_kernelOp_indicator_gt`,
  `exists_r_iterate_indicator_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00246

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

/-! ### Part 1: Inverse and relative iterated maps (`Fact \label{y62}`) -/

section InverseMaps

/-- Inverse iterated map `H_w^{-1}(x) = (x - T_w(ω)) / r_w` along a word `w`. -/
noncomputable def iterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (w : List (Fin L))
    (x : ℝ) : ℝ := (x - H.TWord ω w) / H.rWord w
lemma iterInvMap_def {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (w : List (Fin L)) (x : ℝ) :
    iterInvMap H ω w x = (x - H.TWord ω w) / H.rWord w := rfl
@[simp] lemma iterInvMap_nil {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (x : ℝ) :
    iterInvMap H ω [] x = x := by simp [iterInvMap]
lemma iterInvMap_cons {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (i : Fin L)
    (w : List (Fin L)) (x : ℝ) :
    iterInvMap H ω (i :: w) x = iterInvMap H (shiftSample ω [i]) w ((x - ω [] i) / H.r i) := by
  rw [iterInvMap_def, iterInvMap_def, H.TWord_cons, H.rWord_cons]
  have hi := H.r_ne_zero i; have hw := H.rWord_ne_zero w; field_simp [hi, hw]; ring
lemma iterInvMap_singleton {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (i : Fin L) (x : ℝ) :
    iterInvMap H ω [i] x = (x - ω [] i) / H.r i := by rw [iterInvMap_cons, iterInvMap_nil]
/-- Concatenation law `H_{uv}^{-1}(x) = H_{u → uv}^{-1}(H_u^{-1}(x))`. -/
lemma iterInvMap_append {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (u v : List (Fin L))
    (x : ℝ) :
    iterInvMap H ω (u ++ v) x = iterInvMap H (shiftSample ω u) v (iterInvMap H ω u x) := by
  rw [iterInvMap_def, iterInvMap_def, iterInvMap_def, H.TWord_append, H.rWord_append]
  have hu := H.rWord_ne_zero u; have hv := H.rWord_ne_zero v; field_simp [hu, hv]; ring
lemma iterMap_iterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (w : List (Fin L))
    (x : ℝ) : H.iterMap ω w (iterInvMap H ω w x) = x := by
  rw [H.iterMap_def, iterInvMap_def]; have hw := H.rWord_ne_zero w; field_simp [hw]; ring
lemma iterInvMap_iterMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (w : List (Fin L))
    (x : ℝ) : iterInvMap H ω w (H.iterMap ω w x) = x := by
  rw [iterInvMap_def, H.iterMap_def]; have hw := H.rWord_ne_zero w; field_simp [hw]; ring
lemma iterInvMap_eq_iff {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (w : List (Fin L))
    {x y : ℝ} : iterInvMap H ω w x = y ↔ x = H.iterMap ω w y :=
  ⟨fun h ↦ by rw [← h, iterMap_iterInvMap], fun h ↦ by rw [h, iterInvMap_iterMap]⟩
lemma abs_iterInvMap_sub_iterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (w : List (Fin L)) (x y : ℝ) :
    |iterInvMap H ω w x - iterInvMap H ω w y| = |x - y| / |H.rWord w| := by
  rw [iterInvMap_def, iterInvMap_def, ← sub_div, sub_sub_sub_cancel_right, abs_div]
lemma measurable_iterInvMap_prod {L : ℕ} (H : RandomIFS L) (w : List (Fin L)) :
    Measurable fun p : SampleSpace L × ℝ ↦ iterInvMap H p.1 w p.2 :=
  (measurable_snd.sub ((H.measurable_TWord w).comp measurable_fst)).div_const (H.rWord w)
lemma measurable_iterInvMap {L : ℕ} (H : RandomIFS L) (w : List (Fin L)) (x : ℝ) :
    Measurable fun ω : SampleSpace L ↦ iterInvMap H ω w x :=
  (measurable_iterInvMap_prod H w).comp (measurable_id.prodMk measurable_const)

/-- Relative iterated map `H_{u → uv}(x) := H_v(σ_u ω, x)`. -/
def relIterMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (u v : List (Fin L)) (x : ℝ) : ℝ :=
  H.iterMap (shiftSample ω u) v x
lemma relIterMap_def {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (u v : List (Fin L))
    (x : ℝ) : relIterMap H ω u v x = H.iterMap (shiftSample ω u) v x := rfl
/-- Relative inverse iterated map `H_{u → uv}^{-1}(x) := H_v^{-1}(σ_u ω, x)`. -/
noncomputable def relIterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (u v : List (Fin L))
    (x : ℝ) : ℝ := iterInvMap H (shiftSample ω u) v x
lemma relIterInvMap_def {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (u v : List (Fin L))
    (x : ℝ) : relIterInvMap H ω u v x = iterInvMap H (shiftSample ω u) v x := rfl
lemma iterMap_append_eq_comp_relIterMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (u v : List (Fin L)) (x : ℝ) :
    H.iterMap ω (u ++ v) x = H.iterMap ω u (relIterMap H ω u v x) := H.iterMap_append ω u v x
lemma iterInvMap_append_eq_comp_relIterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (u v : List (Fin L)) (x : ℝ) :
    iterInvMap H ω (u ++ v) x = relIterInvMap H ω u v (iterInvMap H ω u x) :=
  iterInvMap_append H ω u v x
lemma relIterMap_relIterInvMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (u v : List (Fin L)) (x : ℝ) : relIterMap H ω u v (relIterInvMap H ω u v x) = x :=
  iterMap_iterInvMap H (shiftSample ω u) v x
lemma relIterInvMap_relIterMap {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (u v : List (Fin L)) (x : ℝ) : relIterInvMap H ω u v (relIterMap H ω u v x) = x :=
  iterInvMap_iterMap H (shiftSample ω u) v x
lemma measurable_relIterInvMap_prod {L : ℕ} (H : RandomIFS L) (u v : List (Fin L)) :
    Measurable fun p : SampleSpace L × ℝ ↦ relIterInvMap H p.1 u v p.2 :=
  (measurable_iterInvMap_prod H v).comp
    (((measurable_shiftSample u).comp measurable_fst).prodMk measurable_snd)
lemma measurable_relIterInvMap {L : ℕ} (H : RandomIFS L) (u v : List (Fin L)) (x : ℝ) :
    Measurable fun ω : SampleSpace L ↦ relIterInvMap H ω u v x :=
  (measurable_relIterInvMap_prod H u v).comp (measurable_id.prodMk measurable_const)
lemma rWord_homogeneous {L : ℕ} {H : RandomIFS L} {a : ℝ} (hr : ∀ i, H.r i = a)
    (w : List (Fin L)) : H.rWord w = a ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih => rw [H.rWord_cons, hr i, ih, List.length_cons, pow_succ']
lemma iterInvMap_homogeneous {L : ℕ} {H : RandomIFS L} {a : ℝ} (hr : ∀ i, H.r i = a)
    (ω : SampleSpace L) (w : List (Fin L)) (x : ℝ) :
    iterInvMap H ω w x = (x - H.TWord ω w) / a ^ w.length := by
  rw [iterInvMap_def, rWord_homogeneous hr]
lemma relIterInvMap_homogeneous {L : ℕ} {H : RandomIFS L} {a : ℝ} (hr : ∀ i, H.r i = a)
    (ω : SampleSpace L) (u v : List (Fin L)) (x : ℝ) :
    relIterInvMap H ω u v x = (x - H.TWord (shiftSample ω u) v) / a ^ v.length := by
  rw [relIterInvMap_def, iterInvMap_homogeneous hr]
lemma tWord_eq_of_strictPrefixes {L : ℕ} (H : RandomIFS L) (w : List (Fin L))
    {ω₁ ω₂ : SampleSpace L} (h : ∀ p, p <+: w → p.length < w.length → ω₁ p = ω₂ p) :
    H.TWord ω₁ w = H.TWord ω₂ w := by
  induction w generalizing ω₁ ω₂ with
  | nil => rfl
  | cons i w ih =>
    simp only [H.TWord_cons, h [] List.nil_prefix (by simp)]
    exact congrArg (ω₂ [] i + H.r i * ·)
      (ih fun p hp hlen ↦ h (i :: p) (List.cons_prefix_cons.2 ⟨rfl, hp⟩) (by simpa using hlen))
lemma iterInvMap_eq_of_strictPrefixes {L : ℕ} (H : RandomIFS L) (w : List (Fin L)) (x : ℝ)
    {ω₁ ω₂ : SampleSpace L} (h : ∀ p, p <+: w → p.length < w.length → ω₁ p = ω₂ p) :
    iterInvMap H ω₁ w x = iterInvMap H ω₂ w x := by
  rw [iterInvMap_def, iterInvMap_def, tWord_eq_of_strictPrefixes H w h]
lemma iterInvMap_eq_of_eqOn_lt_length {L : ℕ} (H : RandomIFS L) (w : List (Fin L)) (x : ℝ)
    {ω₁ ω₂ : SampleSpace L} (h : ∀ p, p.length < w.length → ω₁ p = ω₂ p) :
    iterInvMap H ω₁ w x = iterInvMap H ω₂ w x :=
  iterInvMap_eq_of_strictPrefixes H w x fun p _ hlen ↦ h p hlen
lemma relIterInvMap_eq_of_strictPrefixes {L : ℕ} (H : RandomIFS L) (u v : List (Fin L))
    (x : ℝ) {ω₁ ω₂ : SampleSpace L}
    (h : ∀ p, p <+: v → p.length < v.length → ω₁ (u ++ p) = ω₂ (u ++ p)) :
    relIterInvMap H ω₁ u v x = relIterInvMap H ω₂ u v x :=
  iterInvMap_eq_of_strictPrefixes H v x fun p hp hlen ↦ h p hp hlen
lemma relIterInvMap_eq_of_eqOn_prefix {L : ℕ} (H : RandomIFS L) (u v : List (Fin L)) (x : ℝ)
    {ω₁ ω₂ : SampleSpace L} (h : ∀ p, p.length < v.length → ω₁ (u ++ p) = ω₂ (u ++ p)) :
    relIterInvMap H ω₁ u v x = relIterInvMap H ω₂ u v x :=
  relIterInvMap_eq_of_strictPrefixes H u v x fun p _ hlen ↦ h p hlen

end InverseMaps

/-! ### Part 2: Branching descendant sets -/

section BranchingSets

/-- Length-`k` prefix of a finite word `w : Fin n → α`. -/
def wordPrefix {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k ≤ n) : List α :=
  List.ofFn fun j : Fin k ↦ w ⟨j.1, lt_of_lt_of_le j.2 hk⟩
lemma wordPrefix_def {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    wordPrefix w k hk = List.ofFn fun j : Fin k ↦ w ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl
@[simp] lemma wordPrefix_length {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    (wordPrefix w k hk).length = k := by simp [wordPrefix]
@[simp] lemma wordPrefix_zero {n : ℕ} {α : Type*} (w : Fin n → α) (hk : 0 ≤ n) :
    wordPrefix w 0 hk = [] := rfl
lemma wordPrefix_self {n : ℕ} {α : Type*} (w : Fin n → α) :
    wordPrefix w n le_rfl = List.ofFn w := rfl
lemma wordPrefix_take {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    wordPrefix w k hk = (List.ofFn w).take k :=
  List.ext_getElem (by simp [hk]) fun _ _ _ ↦ by simp [wordPrefix]
lemma wordPrefix_one {n : ℕ} {α : Type*} (w : Fin n → α) (hk : 1 ≤ n) :
    wordPrefix w 1 hk = [w ⟨0, hk⟩] := by simp [wordPrefix, List.ofFn_succ]
lemma wordPrefix_succ {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k + 1 ≤ n) :
    wordPrefix w (k + 1) hk = wordPrefix w k (Nat.le_of_succ_le hk) ++ [w ⟨k, hk⟩] := by
  refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
  simp only [wordPrefix_def, List.getElem_append, List.getElem_ofFn, List.length_ofFn]
  split_ifs with hlt
  · rfl
  · have hj : j = k := by simp only [wordPrefix_length] at hj1; omega
    subst hj; simp
lemma wordPrefix_prefix {n : ℕ} {α : Type*} (w : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    wordPrefix w k hk <+: List.ofFn w := by rw [wordPrefix_take]; exact List.take_prefix k _

/-- Concatenation of two finite words `u : Fin m → α` and `v : Fin r → α`. -/
def concatFinMap {m r : ℕ} {α : Type*} (u : Fin m → α) (v : Fin r → α) : Fin (m + r) → α :=
  fun k ↦ if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩
lemma ofFn_concatFinMap {m r : ℕ} {α : Type*} (u : Fin m → α) (v : Fin r → α) :
    List.ofFn (concatFinMap u v) = List.ofFn u ++ List.ofFn v := by
  refine List.ext_getElem (by simp) fun k _ _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]; split_ifs with hlt <;>
    · rw [List.length_ofFn] at hlt; simp [concatFinMap, hlt]
lemma concatFinMap_injective {m r : ℕ} {α : Type*} :
    Function.Injective (fun p : (Fin m → α) × (Fin r → α) ↦ concatFinMap p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq; dsimp only at heq
  have hlist : List.ofFn u₁ ++ List.ofFn v₁ = List.ofFn u₂ ++ List.ofFn v₂ := by
    rw [← ofFn_concatFinMap, ← ofFn_concatFinMap, heq]
  have hu : List.ofFn u₁ = List.ofFn u₂ := by
    simpa [List.take_append_of_le_length] using congrArg (List.take m) hlist
  have hv : List.ofFn v₁ = List.ofFn v₂ := by rw [hu] at hlist; exact List.append_cancel_left hlist
  exact Prod.ext (List.ofFn_injective hu) (List.ofFn_injective hv)
lemma wordPrefix_concatFinMap_le {m r : ℕ} {α : Type*} (u : Fin m → α) (v : Fin r → α)
    {k : ℕ} (hkm : k ≤ m) (hk : k ≤ m + r) :
    wordPrefix (concatFinMap u v) k hk = wordPrefix u k hkm := by
  rw [wordPrefix_take, ofFn_concatFinMap,
    List.take_append_of_le_length (by simp [hkm]), wordPrefix_take]
lemma wordPrefix_concatFinMap_ge {m r : ℕ} {α : Type*} (u : Fin m → α) (v : Fin r → α)
    {k : ℕ} (hmk : m ≤ k) (hk : k ≤ m + r) :
    wordPrefix (concatFinMap u v) k hk = List.ofFn u ++ wordPrefix v (k - m) (by omega) := by
  rw [wordPrefix_take, ofFn_concatFinMap, List.take_append,
    List.take_of_length_le (by simp [hmk]), List.length_ofFn, wordPrefix_take]
lemma wordPrefix_finCons_one {n : ℕ} {α : Type*} (i : α) (u : Fin (n + 1) → α) :
    wordPrefix (Fin.cons i u) 1 (by omega) = [i] := by rw [wordPrefix_one]; rfl
lemma wordPrefix_finCons_succ {n : ℕ} {α : Type*} (i : α) (u : Fin (n + 1) → α)
    {k : ℕ} (hk : k ≤ n + 1) :
    wordPrefix (Fin.cons i u) (k + 1) (Nat.succ_le_succ hk) = i :: wordPrefix u k hk := by
  rw [wordPrefix_take, List.ofFn_cons, List.take_succ_cons, wordPrefix_take]

/-- Set `\mathfrak{D}_n(x, A)` of length-`n` words whose inverse iterate sends `x` into `A`. -/
noncomputable def landingBranchSet {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ)
    (x : ℝ) (A : Set ℝ) : Finset (Fin n → Fin L) :=
  @Finset.filter (Fin n → Fin L) (fun w ↦ iterInvMap H ω (List.ofFn w) x ∈ A)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
@[simp] lemma mem_landingBranchSet {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L} {n : ℕ} {x : ℝ}
    {A : Set ℝ} {w : Fin n → Fin L} :
    w ∈ landingBranchSet H ω n x A ↔ iterInvMap H ω (List.ofFn w) x ∈ A := by
  classical
  simp [landingBranchSet]
/-- Cardinality `#\mathfrak{D}_n(x, A)` of landing branches. -/
noncomputable def landingBranchCount {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ)
    (x : ℝ) (A : Set ℝ) : ℕ := (landingBranchSet H ω n x A).card
lemma landingBranchCount_def {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ) (x : ℝ)
    (A : Set ℝ) : landingBranchCount H ω n x A = (landingBranchSet H ω n x A).card := rfl
lemma landingBranchCount_le_pow {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ) (x : ℝ)
    (A : Set ℝ) : landingBranchCount H ω n x A ≤ L ^ n := (Finset.card_le_univ _).trans_eq (by simp)
lemma landingBranchSet_mono {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ) (x : ℝ)
    {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) :
    landingBranchSet H ω n x A₁ ⊆ landingBranchSet H ω n x A₂ := fun _ hw ↦
  mem_landingBranchSet.2 (hA (mem_landingBranchSet.1 hw))
lemma landingBranchCount_mono {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (n : ℕ) (x : ℝ)
    {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) :
    landingBranchCount H ω n x A₁ ≤ landingBranchCount H ω n x A₂ :=
  Finset.card_le_card (landingBranchSet_mono H ω n x hA)

/-- Surviving branching set requiring all strict nonempty prefixes `1 ≤ k < n` to remain in `T`
(avoiding `\Theta`) and the final level-`n` iterate to land in `A`. -/
noncomputable def survivingBranchSet {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (T : Set ℝ)
    (n : ℕ) (x : ℝ) (A : Set ℝ) : Finset (Fin n → Fin L) :=
  @Finset.filter (Fin n → Fin L)
    (fun w ↦ (∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n),
        iterInvMap H ω (wordPrefix w k hk2.le) x ∈ T) ∧
      iterInvMap H ω (List.ofFn w) x ∈ A)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
@[simp] lemma mem_survivingBranchSet {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L} {T : Set ℝ}
    {n : ℕ} {x : ℝ} {A : Set ℝ} {w : Fin n → Fin L} :
    w ∈ survivingBranchSet H ω T n x A ↔
      (∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n), iterInvMap H ω (wordPrefix w k hk2.le) x ∈ T) ∧
      iterInvMap H ω (List.ofFn w) x ∈ A := by
  classical
  simp [survivingBranchSet]
/-- Surviving branching count `\mathcal{Z}_n(x, A)` inside type space `T`. -/
noncomputable def survivingBranchCount {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) : ℕ := (survivingBranchSet H ω T n x A).card
lemma survivingBranchCount_def {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (T : Set ℝ)
    (n : ℕ) (x : ℝ) (A : Set ℝ) :
    survivingBranchCount H ω T n x A = (survivingBranchSet H ω T n x A).card := rfl
lemma survivingBranchSet_subset_landingBranchSet {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    survivingBranchSet H ω T n x A ⊆ landingBranchSet H ω n x A := fun _ hw ↦
  mem_landingBranchSet.2 (mem_survivingBranchSet.1 hw).2
lemma survivingBranchCount_le_landingBranchCount {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    survivingBranchCount H ω T n x A ≤ landingBranchCount H ω n x A :=
  Finset.card_le_card (survivingBranchSet_subset_landingBranchSet H ω T n x A)
lemma survivingBranchCount_le_pow {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (T : Set ℝ)
    (n : ℕ) (x : ℝ) (A : Set ℝ) : survivingBranchCount H ω T n x A ≤ L ^ n :=
  (survivingBranchCount_le_landingBranchCount H ω T n x A).trans
    (landingBranchCount_le_pow _ _ _ _ _)
lemma survivingBranchSet_mono {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    {T₁ T₂ : Set ℝ} (hT : T₁ ⊆ T₂) (n : ℕ) (x : ℝ) {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) :
    survivingBranchSet H ω T₁ n x A₁ ⊆ survivingBranchSet H ω T₂ n x A₂ := fun _ hw ↦
  let ⟨h1, h2⟩ := mem_survivingBranchSet.1 hw
  mem_survivingBranchSet.2 ⟨fun k hk1 hk2 ↦ hT (h1 k hk1 hk2), hA h2⟩
lemma survivingBranchCount_mono {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L)
    {T₁ T₂ : Set ℝ} (hT : T₁ ⊆ T₂) (n : ℕ) (x : ℝ) {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) :
    survivingBranchCount H ω T₁ n x A₁ ≤ survivingBranchCount H ω T₂ n x A₂ :=
  Finset.card_le_card (survivingBranchSet_mono H ω hT n x hA)

lemma measurable_landingBranchCount_prod {L : ℕ} (H : RandomIFS L) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    Measurable fun p : SampleSpace L × ℝ ↦ landingBranchCount H p.1 n p.2 A := by
  classical
  have hsum : (fun p : SampleSpace L × ℝ ↦ landingBranchCount H p.1 n p.2 A) = fun p ↦
      ∑ w : Fin n → Fin L, if iterInvMap H p.1 (List.ofFn w) p.2 ∈ A then (1 : ℕ) else 0 := by
    ext p; rw [landingBranchCount_def, landingBranchSet, Finset.card_filter]
  rw [hsum]; exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
    (hA.preimage (measurable_iterInvMap_prod H (List.ofFn w))) measurable_const measurable_const
lemma measurable_landingBranchCount {L : ℕ} (H : RandomIFS L) (n : ℕ) (x : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : Measurable fun ω : SampleSpace L ↦ landingBranchCount H ω n x A :=
  (measurable_landingBranchCount_prod H n hA).comp (measurable_id.prodMk measurable_const)
lemma measurable_survivingBranchCount_prod {L : ℕ} (H : RandomIFS L) {T : Set ℝ}
    (hT : MeasurableSet T) (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun p : SampleSpace L × ℝ ↦ survivingBranchCount H p.1 T n p.2 A := by
  classical
  let fT (w : Fin n → Fin L) (k : ℕ) (p : SampleSpace L × ℝ) : ℕ :=
    if hkn : k < n then if iterInvMap H p.1 (wordPrefix w k hkn.le) p.2 ∈ T then 1 else 0 else 1
  have hsum : (fun p : SampleSpace L × ℝ ↦ survivingBranchCount H p.1 T n p.2 A) =
      fun p ↦ ∑ w : Fin n → Fin L, (∏ k ∈ Finset.Ico 1 n, fT w k p) *
        if iterInvMap H p.1 (List.ofFn w) p.2 ∈ A then 1 else 0 := by
    ext p; rw [survivingBranchCount_def, survivingBranchSet, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hall : ∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n),
        iterInvMap H p.1 (wordPrefix w k hk2.le) p.2 ∈ T
    · have hp1 : (∏ k ∈ Finset.Ico 1 n, fT w k p) = 1 := Finset.prod_eq_one fun k hk ↦ by
        rcases Finset.mem_Ico.1 hk with ⟨hk1, hk2⟩; simp [fT, hk2, hall k hk1 hk2]
      rw [hp1, one_mul]; by_cases hA2 : iterInvMap H p.1 (List.ofFn w) p.2 ∈ A
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hall, hA2⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hA2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hA2 h.2),
          ite_eq_right_of_eq_false _ _ (eq_false hA2)]
    · have hall' := hall; push Not at hall'; rcases hall' with ⟨k, hk1, hk2, hnot⟩
      have hp0 : (∏ k ∈ Finset.Ico 1 n, fT w k p) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hk1, hk2⟩) (by simp [fT, hk2, hnot])
      rw [hp0, zero_mul, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hall h.1)]
  rw [hsum]; refine Finset.measurable_sum _ fun w _ ↦ Measurable.mul
    (Finset.measurable_prod _ fun k _ ↦ ?_)
    (Measurable.ite (hA.preimage (measurable_iterInvMap_prod H (List.ofFn w)))
      measurable_const measurable_const)
  by_cases hkn : k < n
  · simp only [fT, hkn, ↓reduceDIte]
    exact Measurable.ite (hT.preimage (measurable_iterInvMap_prod H (wordPrefix w k hkn.le)))
      measurable_const measurable_const
  · simp only [fT, hkn, ↓reduceDIte]; exact measurable_const
lemma measurable_survivingBranchCount {L : ℕ} (H : RandomIFS L) {T : Set ℝ}
    (hT : MeasurableSet T) (n : ℕ) (x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun ω : SampleSpace L ↦ survivingBranchCount H ω T n x A :=
  (measurable_survivingBranchCount_prod H hT n hA).comp (measurable_id.prodMk measurable_const)

lemma concatFinMap_mem_landingBranchSet_of_landing {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L}
    {m r : ℕ} {x : ℝ} {A : Set ℝ} {w : Fin m → Fin L} {j : Fin r → Fin L}
    (hj : j ∈ landingBranchSet H (shiftSample ω (List.ofFn w)) r
      (iterInvMap H ω (List.ofFn w) x) A) :
    concatFinMap w j ∈ landingBranchSet H ω (m + r) x A := by
  rw [mem_landingBranchSet, ofFn_concatFinMap, iterInvMap_append]; exact mem_landingBranchSet.1 hj
lemma concatFinMap_mem_landingBranchSet {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L}
    {T : Set ℝ} {m r : ℕ} {x : ℝ} {A : Set ℝ} {w : Fin m → Fin L} {j : Fin r → Fin L}
    (_hw : w ∈ landingBranchSet H ω m x T)
    (hj : j ∈ survivingBranchSet H (shiftSample ω (List.ofFn w)) T r
      (iterInvMap H ω (List.ofFn w) x) A) :
    concatFinMap w j ∈ landingBranchSet H ω (m + r) x A :=
  concatFinMap_mem_landingBranchSet_of_landing
    (survivingBranchSet_subset_landingBranchSet _ _ _ _ _ _ hj)
lemma concatFinMap_mem_survivingBranchSet {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L}
    {T : Set ℝ} {m r : ℕ} {x : ℝ} {A : Set ℝ} {w : Fin m → Fin L} {j : Fin r → Fin L}
    (hw : w ∈ survivingBranchSet H ω T m x T)
    (hj : j ∈ survivingBranchSet H (shiftSample ω (List.ofFn w)) T r
      (iterInvMap H ω (List.ofFn w) x) A) :
    concatFinMap w j ∈ survivingBranchSet H ω T (m + r) x A := by
  obtain ⟨hw1, hw2⟩ := mem_survivingBranchSet.1 hw; obtain ⟨hj1, hj2⟩ := mem_survivingBranchSet.1 hj
  refine mem_survivingBranchSet.2 ⟨fun k hk1 hk2 ↦ ?_,
    by rw [ofFn_concatFinMap, iterInvMap_append]; exact hj2⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · rw [wordPrefix_concatFinMap_le w j hlt.le hk2.le]; exact hw1 k hk1 hlt
  · rw [wordPrefix_concatFinMap_le w j le_rfl hk2.le, wordPrefix_self]; exact hw2
  · rw [wordPrefix_concatFinMap_ge w j hgt.le hk2.le, iterInvMap_append]
    exact hj1 (k - m) (by omega) (by omega)
lemma sum_survivingBranchCount_le_landingBranchCount_add {L : ℕ} (H : RandomIFS L)
    (ω : SampleSpace L) (T : Set ℝ) (m r : ℕ) (x : ℝ) (A : Set ℝ) :
    ∑ w ∈ landingBranchSet H ω m x T,
      survivingBranchCount H (shiftSample ω (List.ofFn w)) T r
        (iterInvMap H ω (List.ofFn w) x) A ≤ landingBranchCount H ω (m + r) x A := by
  let S := (landingBranchSet H ω m x T).sigma fun w ↦
    survivingBranchSet H (shiftSample ω (List.ofFn w)) T r (iterInvMap H ω (List.ofFn w) x) A
  have hcard : S.card = ∑ w ∈ landingBranchSet H ω m x T, survivingBranchCount H
      (shiftSample ω (List.ofFn w)) T r (iterInvMap H ω (List.ofFn w) x) A := by
    simp [S, survivingBranchCount_def]
  rw [← hcard, landingBranchCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ concatFinMap p.1 p.2)
    (fun p hp ↦ concatFinMap_mem_landingBranchSet (Finset.mem_sigma.1 hp).1
      (Finset.mem_sigma.1 hp).2) fun p₁ _ p₂ _ heq ↦ ?_
  rcases Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L) (p₁.1, p₁.2) (p₂.1, p₂.2) heq)
    with ⟨h1, h2⟩
  exact Sigma.ext h1 (heq_of_eq h2)
lemma mem_survivingBranchSet_finCons {L : ℕ} {H : RandomIFS L} {ω : SampleSpace L}
    {T : Set ℝ} {n : ℕ} {x : ℝ} {A : Set ℝ} {i : Fin L} {u : Fin (n + 1) → Fin L} :
    Fin.cons i u ∈ survivingBranchSet H ω T (n + 2) x A ↔
      iterInvMap H ω [i] x ∈ T ∧
      u ∈ survivingBranchSet H (shiftSample ω [i]) T (n + 1) (iterInvMap H ω [i] x) A := by
  simp only [mem_survivingBranchSet]; constructor
  · rintro ⟨hT, hA⟩
    refine ⟨by simpa [wordPrefix_finCons_one] using hT 1 (by omega) (by omega),
      ⟨fun k hk1 hk2 ↦ ?_, by rwa [List.ofFn_cons, ← List.singleton_append, iterInvMap_append]
        at hA⟩⟩
    have hstep := hT (k + 1) (by omega) (by omega)
    rwa [wordPrefix_finCons_succ i u (by omega : k ≤ n + 1), ← List.singleton_append,
      iterInvMap_append] at hstep
  · rintro ⟨hiT, huT, huA⟩; refine ⟨fun k hk1 hk2 ↦ ?_,
      by rw [List.ofFn_cons, ← List.singleton_append, iterInvMap_append]; exact huA⟩
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1'
    · simpa [wordPrefix_finCons_one] using hiT
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [wordPrefix_finCons_succ i u (by omega : k' ≤ n + 1), ← List.singleton_append,
        iterInvMap_append]; exact huT k' (by omega) (by omega)
lemma survivingBranchCount_one {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (T : Set ℝ)
    (x : ℝ) (A : Set ℝ) :
    (survivingBranchCount H ω T 1 x A : ℝ) =
      ∑ i : Fin L, A.indicator (fun _ ↦ (1 : ℝ)) (iterInvMap H ω [i] x) := by
  classical
  let e : (Fin 1 → Fin L) ≃ Fin L :=
    ⟨fun w ↦ w 0, fun i _ ↦ i, fun w ↦ by ext j; fin_cases j; rfl, fun _ ↦ rfl⟩
  have hcard : survivingBranchCount H ω T 1 x A =
      (Finset.univ.filter fun i : Fin L ↦ iterInvMap H ω [i] x ∈ A).card := by
    rw [survivingBranchCount_def]; refine Finset.card_equiv e fun w ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_survivingBranchSet, e]
    exact ⟨fun ⟨_, hA⟩ ↦ by simpa [List.ofFn_succ] using hA,
      fun hi ↦ ⟨fun k hk1 hk2 ↦ by omega, by simpa [List.ofFn_succ] using hi⟩⟩
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : iterInvMap H ω [i] x ∈ A <;> simp [hi]
lemma survivingBranchCount_succ_succ {L : ℕ} (H : RandomIFS L) (ω : SampleSpace L) (T : Set ℝ)
    (n : ℕ) (x : ℝ) (A : Set ℝ) :
    (survivingBranchCount H ω T (n + 2) x A : ℝ) =
      ∑ i : Fin L, T.indicator
        (fun z ↦ (survivingBranchCount H (shiftSample ω [i]) T (n + 1) z A : ℝ))
        (iterInvMap H ω [i] x) := by
  classical
  let e : ((_i : Fin L) × (Fin (n + 1) → Fin L)) ≃ (Fin (n + 2) → Fin L) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun w ↦ ⟨w 0, Fin.tail w⟩,
      fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (by ext j; simp)), fun w ↦ Fin.cons_self_tail w⟩
  let S : Finset ((_i : Fin L) × (Fin (n + 1) → Fin L)) := Finset.univ.sigma fun i ↦
    if iterInvMap H ω [i] x ∈ T then
      survivingBranchSet H (shiftSample ω [i]) T (n + 1) (iterInvMap H ω [i] x) A else ∅
  have hcard : survivingBranchCount H ω T (n + 2) x A = S.card := by
    rw [survivingBranchCount_def]; refine Finset.card_equiv e.symm fun w ↦ ?_
    change w ∈ survivingBranchSet H ω T (n + 2) x A ↔ ⟨w 0, Fin.tail w⟩ ∈ S
    have hcons := mem_survivingBranchSet_finCons (H := H) (ω := ω) (T := T) (n := n) (x := x)
      (A := A) (i := w 0) (u := Fin.tail w)
    rw [Fin.cons_self_tail w] at hcons; rw [hcons]
    by_cases hi : iterInvMap H ω [w 0] x ∈ T <;> simp [S, hi]
  rw [hcard, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : iterInvMap H ω [i] x ∈ T <;> simp [hi, survivingBranchCount_def]

end BranchingSets

/-! ### Part 3: Subtree independence and prefix-suffix decomposition -/

section SubtreeIndependence

/-- Words of length strictly less than `m`. -/
def preWords (L m : ℕ) : Set (List (Fin L)) := {u : List (Fin L) | u.length < m}
lemma preWords_def (L m : ℕ) : preWords L m = {u : List (Fin L) | u.length < m} := rfl
/-- Words of length at least `m`. -/
def postWords (L m : ℕ) : Set (List (Fin L)) := {u : List (Fin L) | m ≤ u.length}
lemma postWords_def (L m : ℕ) : postWords L m = {u : List (Fin L) | m ≤ u.length} := rfl
lemma disjoint_preWords_postWords (L m : ℕ) : Disjoint (preWords L m) (postWords L m) := by
  rw [Set.disjoint_left]; intro u hu1 hu2
  rw [preWords_def, Set.mem_ofPred_eq] at hu1; rw [postWords_def, Set.mem_ofPred_eq] at hu2; omega
/-- Product probability measure on coordinates of length `< m`. -/
noncomputable def preProbMeasure {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    Measure (preWords L m → (Fin L → ℝ)) := Measure.infinitePi (fun _ ↦ H.law)
lemma preProbMeasure_def {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    preProbMeasure H m = Measure.infinitePi (fun _ : preWords L m ↦ H.law) := rfl
instance instIsProbabilityMeasurePreProbMeasure {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    IsProbabilityMeasure (preProbMeasure H m) := by rw [preProbMeasure_def]; infer_instance
/-- Product probability measure on coordinates of length `≥ m`. -/
noncomputable def postProbMeasure {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    Measure (postWords L m → (Fin L → ℝ)) := Measure.infinitePi (fun _ ↦ H.law)
lemma postProbMeasure_def {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    postProbMeasure H m = Measure.infinitePi (fun _ : postWords L m ↦ H.law) := rfl
instance instIsProbabilityMeasurePostProbMeasure {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    IsProbabilityMeasure (postProbMeasure H m) := by rw [postProbMeasure_def]; infer_instance
/-- Split a sample tree into its length-`< m` prefix part and length-`≥ m` suffix part. -/
def splitSample {L : ℕ} (m : ℕ) (ω : SampleSpace L) :
    (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ)) :=
  (fun u ↦ ω u.1, fun u ↦ ω u.1)
lemma splitSample_def {L : ℕ} (m : ℕ) (ω : SampleSpace L) :
    splitSample m ω = (fun u ↦ ω u.1, fun u ↦ ω u.1) := rfl
/-- Recombine a prefix sample and a suffix sample into a full `SampleSpace L`. -/
def joinSample {L : ℕ} (m : ℕ)
    (p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))) : SampleSpace L :=
  fun u ↦ if hu : u.length < m then p.1 ⟨u, hu⟩ else p.2 ⟨u, not_lt.1 hu⟩
lemma joinSample_def {L : ℕ} (m : ℕ)
    (p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))) (u : List (Fin L)) :
    joinSample m p u = if hu : u.length < m then p.1 ⟨u, hu⟩ else p.2 ⟨u, not_lt.1 hu⟩ := rfl
/-- Extend a prefix sample to `SampleSpace L` by `0` on words of length `≥ m`. -/
def preExtSample {L : ℕ} (m : ℕ) (ω₁ : preWords L m → (Fin L → ℝ)) : SampleSpace L :=
  fun u ↦ if hu : u.length < m then ω₁ ⟨u, hu⟩ else 0
lemma preExtSample_def {L : ℕ} (m : ℕ) (ω₁ : preWords L m → (Fin L → ℝ)) (u : List (Fin L)) :
    preExtSample m ω₁ u = if hu : u.length < m then ω₁ ⟨u, hu⟩ else 0 := rfl
/-- Extract the shifted subtree at word `List.ofFn i` from a suffix sample. -/
def postShiftSample {L : ℕ} (m : ℕ) (ω₂ : postWords L m → (Fin L → ℝ)) (i : Fin m → Fin L) :
    SampleSpace L := fun v ↦ ω₂ ⟨List.ofFn i ++ v, by simp [postWords]⟩
lemma postShiftSample_def {L : ℕ} (m : ℕ) (ω₂ : postWords L m → (Fin L → ℝ))
    (i : Fin m → Fin L) (v : List (Fin L)) :
    postShiftSample m ω₂ i v = ω₂ ⟨List.ofFn i ++ v, by simp [postWords]⟩ := rfl
lemma measurable_splitSample {L : ℕ} (m : ℕ) : Measurable (splitSample (L := L) m) :=
  (measurable_pi_iff.2 fun u ↦ measurable_pi_apply u.1).prodMk
    (measurable_pi_iff.2 fun u ↦ measurable_pi_apply u.1)
lemma measurable_joinSample {L : ℕ} (m : ℕ) : Measurable (joinSample (L := L) m) :=
  measurable_pi_iff.2 fun u ↦ by
    by_cases hu : u.length < m
    · simp only [joinSample, hu, ↓reduceDIte]
      exact (measurable_pi_apply (⟨u, hu⟩ : preWords L m)).comp measurable_fst
    · simp only [joinSample, hu, ↓reduceDIte]
      exact (measurable_pi_apply (⟨u, not_lt.1 hu⟩ : postWords L m)).comp measurable_snd
lemma measurable_preExtSample {L : ℕ} (m : ℕ) : Measurable (preExtSample (L := L) m) :=
  measurable_pi_iff.2 fun u ↦ by
    by_cases hu : u.length < m
    · simp only [preExtSample, hu, ↓reduceDIte]; exact measurable_pi_apply (⟨u, hu⟩ : preWords L m)
    · simp only [preExtSample, hu, ↓reduceDIte]; exact measurable_const
lemma measurable_postShiftSample {L : ℕ} (m : ℕ) (i : Fin m → Fin L) :
    Measurable fun ω₂ : postWords L m → (Fin L → ℝ) ↦ postShiftSample m ω₂ i :=
  measurable_pi_iff.2 fun v ↦
    measurable_pi_apply (⟨List.ofFn i ++ v, by simp [postWords]⟩ : postWords L m)
@[simp] lemma joinSample_splitSample {L : ℕ} (m : ℕ) (ω : SampleSpace L) :
    joinSample m (splitSample m ω) = ω := by
  ext u j; by_cases hu : u.length < m <;> simp [joinSample, splitSample, hu]
@[simp] lemma splitSample_joinSample {L : ℕ} (m : ℕ)
    (p : (preWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))) :
    splitSample m (joinSample m p) = p := by
  ext1
  · ext u j; have hu : u.1.length < m := u.2; simp [splitSample, joinSample, hu]
  · ext u j; have hu : ¬ u.1.length < m := not_lt.2 u.2; simp [splitSample, joinSample, hu]
lemma shiftSample_joinSample {L : ℕ} (m : ℕ) (ω₁ : preWords L m → (Fin L → ℝ))
    (ω₂ : postWords L m → (Fin L → ℝ)) (i : Fin m → Fin L) :
    shiftSample (joinSample m (ω₁, ω₂)) (List.ofFn i) = postShiftSample m ω₂ i := by
  ext v j; rw [shiftSample_def, joinSample_def, postShiftSample_def]; simp
lemma tWord_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ))
    {w : List (Fin L)} (hw : w.length ≤ m) :
    H.TWord (joinSample m (ω₁, ω₂)) w = H.TWord (preExtSample m ω₁) w :=
  tWord_eq_of_strictPrefixes H w fun p _ hp ↦ by
    have hpm : p.length < m := lt_of_lt_of_le hp hw; simp [joinSample, preExtSample, hpm]
lemma iterInvMap_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ))
    {w : List (Fin L)} (hw : w.length ≤ m) (x : ℝ) :
    iterInvMap H (joinSample m (ω₁, ω₂)) w x = iterInvMap H (preExtSample m ω₁) w x := by
  rw [iterInvMap_def, iterInvMap_def, tWord_joinSample_eq H m ω₁ ω₂ hw]
lemma landingBranchSet_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ)) (x : ℝ) (A : Set ℝ) :
    landingBranchSet H (joinSample m (ω₁, ω₂)) m x A =
      landingBranchSet H (preExtSample m ω₁) m x A := by
  ext w; simp [iterInvMap_joinSample_eq H m ω₁ ω₂ (by simp : (List.ofFn w).length ≤ m) x]
lemma landingBranchCount_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ)) (x : ℝ) (A : Set ℝ) :
    landingBranchCount H (joinSample m (ω₁, ω₂)) m x A =
      landingBranchCount H (preExtSample m ω₁) m x A := by
  simp [landingBranchCount_def, landingBranchSet_joinSample_eq]
lemma survivingBranchSet_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ))
    (T : Set ℝ) (x : ℝ) (A : Set ℝ) :
    survivingBranchSet H (joinSample m (ω₁, ω₂)) T m x A =
      survivingBranchSet H (preExtSample m ω₁) T m x A := by
  ext w; simp only [mem_survivingBranchSet,
    iterInvMap_joinSample_eq H m ω₁ ω₂ (by simp : (List.ofFn w).length ≤ m) x]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k hk1 hk2 ↦ ?_, h2⟩
  · rw [← iterInvMap_joinSample_eq H m ω₁ ω₂ (by simp [hk2.le]) x]; exact h1 k hk1 hk2
  · rw [iterInvMap_joinSample_eq H m ω₁ ω₂ (by simp [hk2.le]) x]; exact h1 k hk1 hk2
lemma survivingBranchCount_joinSample_eq {L : ℕ} (H : RandomIFS L) (m : ℕ)
    (ω₁ : preWords L m → (Fin L → ℝ)) (ω₂ : postWords L m → (Fin L → ℝ))
    (T : Set ℝ) (x : ℝ) (A : Set ℝ) :
    survivingBranchCount H (joinSample m (ω₁, ω₂)) T m x A =
      survivingBranchCount H (preExtSample m ω₁) T m x A := by
  simp [survivingBranchCount_def, survivingBranchSet_joinSample_eq]

/-- Independence between the root translation vector `ω []` and the shifted subtree at `[i]`. -/
theorem indepFun_root_shiftSample {L : ℕ} (H : RandomIFS L) (i : Fin L) :
    IndepFun (fun ω : SampleSpace L ↦ ω []) (fun ω ↦ shiftSample ω [i]) H.probMeasure :=
  ((H.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    |>.indepFun_set ({[]} : Set (List (Fin L))) {v : List (Fin L) | [i] <+: v}
      (by rw [Set.disjoint_singleton_left]; simp) (fun v ↦ measurable_pi_apply v))).comp
    (measurable_pi_apply (⟨[], mem_singleton []⟩ : ({[]} : Set (List (Fin L)))))
    (measurable_pi_iff.2 fun v ↦
      measurable_pi_apply (⟨i :: v, ⟨v, rfl⟩⟩ : {v : List (Fin L) | [i] <+: v}))

private def postWordPair {L m : ℕ} (p : (Fin m → Fin L) × List (Fin L)) : postWords L m :=
  ⟨List.ofFn p.1 ++ p.2, by simp [postWords]⟩
private lemma postWordPair_inj {L m : ℕ} : Function.Injective (postWordPair (L := L) (m := m)) := by
  rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ heq
  have hlist : List.ofFn i₁ ++ v₁ = List.ofFn i₂ ++ v₂ := congrArg Subtype.val heq
  have hi : List.ofFn i₁ = List.ofFn i₂ := by
    simpa [List.take_append_of_le_length] using congrArg (List.take m) hlist
  have hv : v₁ = v₂ := by rw [hi] at hlist; exact List.append_cancel_left hlist
  exact Prod.ext (List.ofFn_injective hi) hv
private lemma map_postWords_eq_infinitePi {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    (postProbMeasure H m).map (fun ω₂ (i : Fin m → Fin L) ↦ postShiftSample m ω₂ i) =
      Measure.infinitePi (fun _ : Fin m → Fin L ↦ H.probMeasure) := by
  have hfun : (fun ω₂ (i : Fin m → Fin L) ↦ postShiftSample m ω₂ i) =
      (MeasurableEquiv.curry (Fin m → Fin L) (List (Fin L)) (Fin L → ℝ)) ∘
        fun (ω₂ : postWords L m → (Fin L → ℝ)) (p : (Fin m → Fin L) × List (Fin L)) ↦
          ω₂ (postWordPair p) := rfl
  have hm1 : Measurable fun (ω₂ : postWords L m → (Fin L → ℝ))
      (p : (Fin m → Fin L) × List (Fin L)) ↦ ω₂ (postWordPair p) :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (postWordPair p)
  rw [hfun, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable hm1, postProbMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj postWordPair_inj,
    Measure.infinitePi_map_curry (fun (_ : Fin m → Fin L) (_ : List (Fin L)) ↦ H.law),
    H.probMeasure_def]

/-- `postShiftSample m ω₂ i` pushes `postProbMeasure H m` forward to `H.probMeasure`. -/
theorem measurePreserving_postShiftSample {L : ℕ} (H : RandomIFS L) (m : ℕ) (i : Fin m → Fin L) :
    MeasurePreserving (fun ω₂ ↦ postShiftSample m ω₂ i) (postProbMeasure H m) H.probMeasure := by
  refine ⟨measurable_postShiftSample m i, ?_⟩
  rw [show (fun ω₂ ↦ postShiftSample m ω₂ i) = Function.eval i ∘ (fun ω₂ j ↦ postShiftSample m ω₂ j)
      from rfl, ← Measure.map_map (measurable_pi_apply i)
      (measurable_pi_iff.2 fun j ↦ measurable_postShiftSample m j),
    map_postWords_eq_infinitePi H m, Measure.infinitePi_map_eval]

/-- The shifted subtrees `{postShiftSample m ω₂ i}_{i : Fin m → Fin L}` are jointly
independent under `postProbMeasure H m`. -/
theorem iIndepFun_postShiftSample {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    iIndepFun (fun (i : Fin m → Fin L) ω₂ ↦ postShiftSample m ω₂ i) (postProbMeasure H m) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_postShiftSample m i),
    map_postWords_eq_infinitePi H m]
  congr 1; funext i; exact (measurePreserving_postShiftSample H m i).map_eq.symm

/-- Splitting `SampleSpace L` at length `m` is measure-preserving from `H.probMeasure` to
`(preProbMeasure H m).prod (postProbMeasure H m)`. -/
theorem measurePreserving_splitSample {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    MeasurePreserving (splitSample (L := L) m) H.probMeasure
      ((preProbMeasure H m).prod (postProbMeasure H m)) := by
  refine ⟨measurable_splitSample m, ?_⟩
  have hind := (H.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
    |>.indepFun_set (preWords L m) (postWords L m) (disjoint_preWords_postWords L m)
      (fun v ↦ measurable_pi_apply v)
  have h1 : H.probMeasure.map (fun ω (u : preWords L m) ↦ ω u.1) = preProbMeasure H m := by
    rw [H.probMeasure_def, preProbMeasure_def]
    exact Measure.infinitePi_map_restrict' (fun _ ↦ H.law)
  have h2 : H.probMeasure.map (fun ω (u : postWords L m) ↦ ω u.1) = postProbMeasure H m := by
    rw [H.probMeasure_def, postProbMeasure_def]
    exact Measure.infinitePi_map_restrict' (fun _ ↦ H.law)
  rw [show splitSample (L := L) m = fun ω ↦ (fun u : preWords L m ↦ ω u.1, fun u : postWords L m ↦
      ω u.1) from rfl, hind.map_prod_eq_prod_map_map
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply u.1).aemeasurable
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply u.1).aemeasurable, h1, h2]

/-- Joining a prefix sample and a suffix sample is measure-preserving from
`(preProbMeasure H m).prod (postProbMeasure H m)` to `H.probMeasure`. -/
theorem measurePreserving_joinSample {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    MeasurePreserving (joinSample (L := L) m) ((preProbMeasure H m).prod (postProbMeasure H m))
      H.probMeasure := by
  refine ⟨measurable_joinSample m, ?_⟩
  rw [← (measurePreserving_splitSample H m).map_eq,
    Measure.map_map (measurable_joinSample m) (measurable_splitSample m),
    show joinSample (L := L) m ∘ splitSample m = id from funext (joinSample_splitSample m),
    Measure.map_id]

/-- Independence between the length-`< m` prefix coordinates and the family of shifted subtrees
at length-`m` words. -/
theorem indepFun_prefix_subtree {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    IndepFun (fun (ω : SampleSpace L) (u : preWords L m) ↦ ω u.1)
      (fun (ω : SampleSpace L) (i : Fin m → Fin L) ↦ shiftSample ω (List.ofFn i))
      H.probMeasure :=
  ((H.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
    |>.indepFun_set (preWords L m) (postWords L m) (disjoint_preWords_postWords L m)
      (fun v ↦ measurable_pi_apply v)).comp measurable_id
    (measurable_pi_iff.2 fun i ↦ measurable_postShiftSample m i)

/-- The shifted subtrees `{shiftSample ω (List.ofFn i)}_{i : Fin m → Fin L}` are jointly
independent under `H.probMeasure`. -/
theorem iIndepFun_shiftSample {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    iIndepFun (fun (i : Fin m → Fin L) (ω : SampleSpace L) ↦ shiftSample ω (List.ofFn i))
      H.probMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_shiftSample (List.ofFn i))]
  have hmp : MeasurePreserving (fun ω ↦ (splitSample (L := L) m ω).2)
      H.probMeasure (postProbMeasure H m) :=
    ⟨measurable_pi_iff.2 fun u ↦ measurable_pi_apply u.1,
      by rw [H.probMeasure_def, postProbMeasure_def]
         exact Measure.infinitePi_map_restrict' (fun _ ↦ H.law)⟩
  rw [show (fun (ω : SampleSpace L) (i : Fin m → Fin L) ↦ shiftSample ω (List.ofFn i)) =
      (fun ω₂ i ↦ postShiftSample m ω₂ i) ∘ (fun ω ↦ (splitSample m ω).2) from rfl,
    ← Measure.map_map (measurable_pi_iff.2 fun i ↦ measurable_postShiftSample m i)
      hmp.measurable, hmp.map_eq, map_postWords_eq_infinitePi H m]
  congr 1; funext i; exact (H.measurePreserving_shiftSample (List.ofFn i)).map_eq.symm

end SubtreeIndependence

/-! ### Part 4: Expectation identity -/

section ExpectationIdentity

private noncomputable def extOnTypeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ)
    (h : typeSpace a t θ ε → ℝ) : ℝ → ℝ := Function.extend Subtype.val h 0
private lemma extOnTypeSpace_coe {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ)
    (h : typeSpace a t θ ε → ℝ) (y : typeSpace a t θ ε) :
    extOnTypeSpace a t θ ε h y.1 = h y := Subtype.val_injective.extend_apply h 0 y
private lemma extOnTypeSpace_of_notMem {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ)
    (h : typeSpace a t θ ε → ℝ) {z : ℝ} (hz : z ∉ typeSpace a t θ ε) :
    extOnTypeSpace a t θ ε h z = 0 :=
  Function.extend_apply' h (0 : ℝ → ℝ) z (fun ⟨y, hy⟩ ↦ hz (hy ▸ y.2))
private lemma measurable_natCast_real : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top

private lemma integrable_typeKernel_mul {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) {g : typeSpace a H.t H.θ ε → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x : typeSpace a H.t H.θ ε) :
    Integrable (fun y ↦ typeKernel H a ε x y * g y) (typeMeasure a H.t H.θ ε) := by
  let _ : IsFiniteMeasure (typeMeasure a H.t H.θ ε) :=
    isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  refine Integrable.of_bound (((measurable_uncurry_typeKernel H a ε).comp
      measurable_prodMk_left).mul hg).aestronglyMeasurable
    (fullKernelBound H a * max B 0) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (typeKernel_nonneg H ha0.le ε x y)]
  exact mul_le_mul (typeKernel_le_fullKernelBound H ha0.le ε x y)
    ((hB y).trans (le_max_left _ _)) (abs_nonneg _) (fullKernelBound_nonneg H ha0.le)

private lemma integral_withDensity_affine {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (x : ℝ) (i : Fin L)
    (h : typeSpace a H.t H.θ ε → ℝ) :
    ∫ d, extOnTypeSpace a H.t H.θ ε h ((x - d) / a)
        ∂(volume.withDensity fun d ↦ ENNReal.ofReal (H.φ i d)) =
      ∫ y : typeSpace a H.t H.θ ε, branchDensity H a i x y.1 * h y
        ∂typeMeasure a H.t H.θ ε := by
  have hθ : ∀ j, 0 < H.θ j := fun j ↦ (H.isDensity j).θ_pos
  have hTε_meas := measurableSet_typeSpace hL ha0 ha1 H.t hθ hε0
  rw [integral_withDensity_eq_integral_toReal_smul (H.isDensity i).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let f : ℝ → ℝ := fun z ↦ H.φ i (x - a * z) * extOnTypeSpace a H.t H.θ ε h z
  have h_int : (fun d : ℝ ↦ (ENNReal.ofReal (H.φ i d)).toReal •
      extOnTypeSpace a H.t H.θ ε h ((x - d) / a)) = fun d ↦ f ((x - d) / a) := by
    ext d; have hsub : x - a * ((x - d) / a) = d := by field_simp [ha0.ne']; ring
    rw [smul_eq_mul, ENNReal.toReal_ofReal ((H.isDensity i).nonneg d)]; dsimp [f]; rw [hsub]
  have hmp : MeasurePreserving (fun d : ℝ ↦ x - d) volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hf_eq : (fun z : ℝ ↦ a * f z) = (typeSpace a H.t H.θ ε).indicator
      (fun z ↦ branchDensity H a i x z * extOnTypeSpace a H.t H.θ ε h z) := by
    ext z; by_cases hz : z ∈ typeSpace a H.t H.θ ε
    · simp [f, branchDensity_def, hz, mul_assoc]
    · simp [f, hz, extOnTypeSpace_of_notMem _ _ _ _ _ hz]
  calc ∫ d, (ENNReal.ofReal (H.φ i d)).toReal • extOnTypeSpace a H.t H.θ ε h ((x - d) / a)
      = ∫ d, f ((x - d) / a) := by rw [h_int]
    _ = ∫ u, f (u / a) :=
        hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun u ↦ f (u / a))
    _ = ∫ z, a * f z := by
        rw [Measure.integral_comp_div f a, abs_of_pos ha0, smul_eq_mul, ← integral_const_mul]
    _ = ∫ z in typeSpace a H.t H.θ ε,
          branchDensity H a i x z * extOnTypeSpace a H.t H.θ ε h z := by
        rw [hf_eq, integral_indicator hTε_meas]
    _ = ∫ y : typeSpace a H.t H.θ ε, branchDensity H a i x y.1 * h y
          ∂typeMeasure a H.t H.θ ε := by
        rw [← setIntegral_eq_integral_typeMeasure hL ha0 ha1 H.t hθ hε0]
        congr 1; ext y; rw [extOnTypeSpace_coe]

private lemma meas_bdd_kernelOp_iterate {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε)
    {h : typeSpace a H.t H.θ ε → ℝ} (hh_meas : Measurable h) {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) (k : ℕ) :
    let μ := typeMeasure a H.t H.θ ε; let m := typeKernel H a ε
    Measurable ((kernelOp μ m)^[k] h) ∧
      ∀ x, |((kernelOp μ m)^[k] h) x| ≤ B * (fullKernelBound H a * μ.real Set.univ) ^ k := by
  dsimp only; let μ := typeMeasure a H.t H.θ ε; let m := typeKernel H a ε
  let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  induction k with
  | zero => exact ⟨hh_meas, by simpa using hB⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', kernelOp_def]
    have hslice := fun x ↦ integrable_typeKernel_mul H hL ha0 ha1 hε0 ih.1 ih.2 x
    refine ⟨(((measurable_uncurry_typeKernel H a ε).mul
        (ih.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
      fun x ↦ abs_integral_le_integral_abs.trans <| (integral_mono (hslice x).abs
        (integrable_const
          (fullKernelBound H a * (B * (fullKernelBound H a * μ.real Set.univ) ^ k)))
        fun y ↦ ?_).trans_eq (by rw [integral_const, smul_eq_mul, pow_succ]; ring)⟩
    rw [abs_mul, abs_of_nonneg (typeKernel_nonneg H ha0.le ε x y)]
    exact mul_le_mul (typeKernel_le_fullKernelBound H ha0.le ε x y) (ih.2 y) (abs_nonneg _)
      (fullKernelBound_nonneg H ha0.le)

private lemma integrable_root_branch_indicator {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε)
    {Φ : SampleSpace L × ℝ → ℝ} (hΦ_meas : Measurable Φ) {B : ℝ}
    (hΦ_bdd : ∀ ω z, |Φ (ω, z)| ≤ B) (x : ℝ) (i : Fin L) :
    Integrable (fun ω : SampleSpace L ↦
      (typeSpace a H.t H.θ ε).indicator (fun z ↦ Φ (shiftSample ω [i], z))
        (iterInvMap H ω [i] x)) H.probMeasure := by
  have hTε := measurableSet_typeSpace hL ha0 ha1 H.t (fun j ↦ (H.isDensity j).θ_pos) hε0
  have hm_eq : (fun ω : SampleSpace L ↦ (typeSpace a H.t H.θ ε).indicator
      (fun z ↦ Φ (shiftSample ω [i], z)) (iterInvMap H ω [i] x)) =
      fun ω ↦ @ite ℝ (iterInvMap H ω [i] x ∈ typeSpace a H.t H.θ ε)
        (Classical.propDecidable _) (Φ (shiftSample ω [i], iterInvMap H ω [i] x)) 0 := by
    ext ω; by_cases hmem : iterInvMap H ω [i] x ∈ typeSpace a H.t H.θ ε
    · rw [Set.indicator_of_mem hmem, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    · rw [Set.indicator_of_notMem hmem, ite_eq_right_of_eq_false _ _ (eq_false hmem)]
  rw [hm_eq]
  refine Integrable.of_bound (Measurable.ite (hTε.preimage (measurable_iterInvMap H [i] x))
    (hΦ_meas.comp ((measurable_shiftSample [i]).prodMk (measurable_iterInvMap H [i] x)))
    measurable_const).aestronglyMeasurable (max B 0) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; split_ifs; exacts [(hΦ_bdd _ _).trans (le_max_left _ _), by simp]

private lemma integral_root_branch_expectation {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ε : ℝ} (hε0 : 0 < ε)
    {Φ : SampleSpace L × ℝ → ℝ} (hΦ_meas : Measurable Φ) {B : ℝ}
    (hΦ_bdd : ∀ ω z, |Φ (ω, z)| ≤ B) {h : typeSpace a H.t H.θ ε → ℝ}
    (hh_eq : ∀ z (hz : z ∈ typeSpace a H.t H.θ ε), ∫ ω', Φ (ω', z) ∂H.probMeasure = h ⟨z, hz⟩)
    (x : ℝ) (i : Fin L) :
    ∫ ω : SampleSpace L,
        (typeSpace a H.t H.θ ε).indicator (fun z ↦ Φ (shiftSample ω [i], z))
          (iterInvMap H ω [i] x) ∂H.probMeasure =
      ∫ y : typeSpace a H.t H.θ ε, branchDensity H a i x y.1 * h y
        ∂typeMeasure a H.t H.θ ε := by
  let Tε := typeSpace a H.t H.θ ε
  have hTε := measurableSet_typeSpace hL ha0 ha1 H.t (fun j ↦ (H.isDensity j).θ_pos) hε0
  let X : SampleSpace L → ℝ := fun ω ↦ ω [] i
  let Y : SampleSpace L → SampleSpace L := fun ω ↦ shiftSample ω [i]
  have hX : Measurable X := (measurable_pi_apply i).comp (measurable_pi_apply [])
  have hY : Measurable Y := measurable_shiftSample [i]
  have hlaw : H.probMeasure.map X = volume.withDensity (fun d ↦ ENNReal.ofReal (H.φ i d)) := by
    change H.probMeasure.map ((fun v : Fin L → ℝ ↦ v i) ∘ (fun ω : SampleSpace L ↦ ω [])) = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply []),
      RandomIFS.probMeasure_def, Measure.infinitePi_map_eval, H.marginal_law i]
  have hprod : H.probMeasure.map (fun ω ↦ (X ω, Y ω)) =
      (volume.withDensity fun d ↦ ENNReal.ofReal (H.φ i d)).prod H.probMeasure := by
    rw [((indepFun_root_shiftSample H i).comp (measurable_pi_apply i)
        measurable_id).map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      hlaw, (H.measurePreserving_shiftSample [i]).map_eq]
  let F : ℝ × SampleSpace L → ℝ := fun p ↦
    @ite ℝ ((x - p.1) / a ∈ Tε) (Classical.propDecidable _) (Φ (p.2, (x - p.1) / a)) 0
  have hsub : Measurable fun p : ℝ × SampleSpace L ↦ (x - p.1) / a :=
    ((measurable_const.sub measurable_id).div_const a).comp measurable_fst
  have hF_meas : Measurable F := Measurable.ite (hTε.preimage hsub)
    (hΦ_meas.comp (measurable_snd.prodMk hsub)) measurable_const
  have hF_eq : (fun ω : SampleSpace L ↦ Tε.indicator (fun z ↦ Φ (shiftSample ω [i], z))
      (iterInvMap H ω [i] x)) = fun ω ↦ F (X ω, Y ω) := by
    ext ω; rw [iterInvMap_singleton, hr i]
    change Tε.indicator (fun z ↦ Φ (Y ω, z)) ((x - X ω) / a) = F (X ω, Y ω)
    dsimp only [F]; split_ifs with hz
    · exact Set.indicator_of_mem hz _
    · exact Set.indicator_of_notMem hz _
  have _ := (H.isDensity i).isProbabilityMeasure_withDensity
  have hF_int : Integrable F
      ((volume.withDensity fun d ↦ ENNReal.ofReal (H.φ i d)).prod H.probMeasure) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (max B 0) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [F]; split_ifs
    · exact (hΦ_bdd p.2 _).trans (le_max_left _ _)
    · simp
  have hinner : ∀ d : ℝ, ∫ ω', F (d, ω') ∂H.probMeasure =
      extOnTypeSpace a H.t H.θ ε h ((x - d) / a) := fun d ↦ by
    by_cases hz : (x - d) / a ∈ Tε
    · rw [show (x - d) / a = (⟨_, hz⟩ : Tε).1 from rfl, extOnTypeSpace_coe]
      simp only [F, hz, ↓reduceIte]; exact hh_eq _ hz
    · simp only [F, hz, ↓reduceIte, integral_zero, extOnTypeSpace_of_notMem _ _ _ _ _ hz]
  calc ∫ ω : SampleSpace L,
        Tε.indicator (fun z ↦ Φ (shiftSample ω [i], z)) (iterInvMap H ω [i] x) ∂H.probMeasure
      = ∫ ω, F (X ω, Y ω) ∂H.probMeasure := by rw [hF_eq]
    _ = ∫ p, F p ∂((volume.withDensity fun d ↦ ENNReal.ofReal (H.φ i d)).prod H.probMeasure) := by
        rw [← hprod]; exact (integral_map (hX.prodMk hY).aemeasurable
          (hprod ▸ hF_meas.aestronglyMeasurable)).symm
    _ = ∫ d, extOnTypeSpace a H.t H.θ ε h ((x - d) / a)
          ∂(volume.withDensity fun d ↦ ENNReal.ofReal (H.φ i d)) := by
        rw [integral_prod F hF_int]; simp_rw [hinner]
    _ = ∫ y : Tε, branchDensity H a i x y.1 * h y ∂typeMeasure a H.t H.θ ε :=
        integral_withDensity_affine H hL ha0 ha1 hε0 x i h

/-- **Expectation kernel identity**: for a homogeneous RIFS `H` with `0 < L`,
`0 < a < 1`, `0 < ε < epsGeom a H.t H.θ`, measurable `A ⊆ T(ε)`, and `x ∈ T(ε)`,
`𝔼[survivingBranchCount H · T(ε) (n + 1) x A] = ((kernelOp μ m)^[n + 1] 1_A) x`. -/
theorem integral_survivingBranchCount_eq {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    {ε : ℝ} (hε0 : 0 < ε) (_hε : ε < epsGeom a H.t H.θ)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ typeSpace a H.t H.θ ε)
    (x : typeSpace a H.t H.θ ε) (n : ℕ) :
    ∫ ω, (survivingBranchCount H ω (typeSpace a H.t H.θ ε) (n + 1) x.1 A : ℝ) ∂H.probMeasure =
      ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[n + 1]
        (fun y ↦ @ite ℝ (y.1 ∈ A) (Classical.propDecidable _) 1 0)) x := by
  let Tε := typeSpace a H.t H.θ ε; let μ := typeMeasure a H.t H.θ ε; let m := typeKernel H a ε
  let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hTε_meas : MeasurableSet Tε :=
    measurableSet_typeSpace hL ha0 ha1 H.t (fun j ↦ (H.isDensity j).θ_pos) hε0
  let gA : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ A) (Classical.propDecidable _) 1 0
  have hgA_meas : Measurable gA :=
    Measurable.ite (hA_meas.preimage measurable_subtype_coe) measurable_const measurable_const
  have hgA_bdd : ∀ y, |gA y| ≤ 1 := fun y ↦ by dsimp [gA]; split_ifs <;> norm_num
  have hstep : ∀ (Φ : SampleSpace L × ℝ → ℝ) (h : Tε → ℝ) (B : ℝ),
      Measurable Φ → (∀ ω' z, |Φ (ω', z)| ≤ B) →
      (∀ z (hz : z ∈ Tε), ∫ ω', Φ (ω', z) ∂H.probMeasure = h ⟨z, hz⟩) →
      Measurable h → (∃ Bh, ∀ y, |h y| ≤ Bh) → ∀ z : Tε,
      ∫ ω, (∑ i : Fin L, Tε.indicator (fun u ↦ Φ (shiftSample ω [i], u))
        (iterInvMap H ω [i] z.1)) ∂H.probMeasure = kernelOp μ m h z := by
    intro Φ h B hΦm hΦb hΦe hhm ⟨Bh, hhb⟩ z
    rw [integral_finsetSum _ fun i _ ↦
      integrable_root_branch_indicator H hL ha0 ha1 hε0 hΦm hΦb z.1 i]
    trans ∑ i : Fin L, ∫ y : Tε, branchDensity H a i z.1 y.1 * h y ∂μ
    · exact Finset.sum_congr rfl fun i _ ↦
        integral_root_branch_expectation H hL ha0 ha1 hr hε0 hΦm hΦb hΦe z.1 i
    · have hbi : ∀ i : Fin L, Integrable (fun y : Tε ↦ branchDensity H a i z.1 y.1 * h y) μ :=
        fun i ↦ by
        obtain ⟨Mᵢ, hMᵢ⟩ := exists_bound_branchDensity H ha0.le i
        refine Integrable.of_bound (((measurable_branchDensity H a i).comp
            (measurable_const.prodMk measurable_subtype_coe)).mul hhm).aestronglyMeasurable
          (max Mᵢ 0 * max Bh 0) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (branchDensity_nonneg H ha0.le i z.1 y.1)]
        exact mul_le_mul ((hMᵢ z.1 y.1).trans (le_max_left _ _))
          ((hhb y).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      rw [← integral_finsetSum _ fun i _ ↦ hbi i, kernelOp_apply]
      congr 1; ext y; dsimp only [m]; rw [typeKernel_def, fullKernel_def, Finset.sum_mul]
  induction n generalizing x with
  | zero =>
    let Φ₀ : SampleSpace L × ℝ → ℝ := fun p ↦ @ite ℝ (p.2 ∈ A) (Classical.propDecidable _) 1 0
    have hΦ₀_meas : Measurable Φ₀ :=
      Measurable.ite (hA_meas.preimage measurable_snd) measurable_const measurable_const
    have hΦ₀_bdd : ∀ ω' z, |Φ₀ (ω', z)| ≤ 1 := fun _ _ ↦ by dsimp [Φ₀]; split_ifs <;> norm_num
    have hcount : (fun ω : SampleSpace L ↦ (survivingBranchCount H ω Tε 1 x.1 A : ℝ)) =
        fun ω ↦ ∑ i : Fin L, Tε.indicator (fun z ↦ Φ₀ (shiftSample ω [i], z))
          (iterInvMap H ω [i] x.1) := by
      ext ω; rw [survivingBranchCount_one]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : iterInvMap H ω [i] x.1 ∈ A
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (hA_sub hi)]
        dsimp [Φ₀]; rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      · rw [Set.indicator_of_notMem hi]; by_cases hT : iterInvMap H ω [i] x.1 ∈ Tε
        · rw [Set.indicator_of_mem hT]; dsimp [Φ₀]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        · rw [Set.indicator_of_notMem hT]
    have hz0 : ∀ z (hz : z ∈ Tε), ∫ ω', Φ₀ (ω', z) ∂H.probMeasure = gA ⟨z, hz⟩ := fun z _ ↦
      integral_eq_const (ae_of_all _ fun _ ↦ rfl)
    rw [Nat.zero_add, hcount]
    exact hstep Φ₀ gA 1 hΦ₀_meas hΦ₀_bdd hz0 hgA_meas ⟨1, hgA_bdd⟩ x
  | succ n ih =>
    let Φ : SampleSpace L × ℝ → ℝ := fun p ↦ (survivingBranchCount H p.1 Tε (n + 1) p.2 A : ℝ)
    have hΦ_meas : Measurable Φ := measurable_natCast_real.comp
      (measurable_survivingBranchCount_prod H hTε_meas (n + 1) hA_meas)
    have hΦ_bdd : ∀ ω' z, |Φ (ω', z)| ≤ (L : ℝ) ^ (n + 1) := fun ω' z ↦ by
      dsimp only [Φ]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast survivingBranchCount_le_pow H ω' Tε (n + 1) z A
    have hkn := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hgA_meas hgA_bdd (n + 1)
    simp_rw [survivingBranchCount_succ_succ]
    exact (hstep Φ ((kernelOp μ m)^[n + 1] gA) ((L : ℝ) ^ (n + 1)) hΦ_meas hΦ_bdd
      (fun z hz ↦ ih ⟨z, hz⟩) hkn.1 ⟨_, hkn.2⟩ x).trans
      (congrFun (Function.iterate_succ_apply' (kernelOp μ m) (n + 1) gA).symm x)

end ExpectationIdentity

/-! ### Part 5: Restricted operator lower bound and supercriticality -/

section SupercriticalBranching

private lemma typeSpace_subset_typeSpace_of_add {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) :
    typeSpace a t θ (ε + η) ⊆ typeSpace a t θ ε := by
  intro x hx; rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ (add_pos hε0 hη0)] at hx
  rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0]
  rcases mem_iUnion.1 hx with ⟨i, h1, h2⟩; exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩

private lemma volume_real_typeSpace_sdiff_le {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) :
    volume.real (typeSpace a t θ ε \ typeSpace a t θ (ε + η)) ≤
      2 * (preTypeCompCount a t θ : ℝ) * η := by
  let U := ⋃ i : Fin (preTypeCompCount a t θ),
    (Icc (compLeft a t θ i + ε) (compLeft a t θ i + ε + η) ∪
      Icc (compRight a t θ i - ε - η) (compRight a t θ i - ε))
  have hsub : typeSpace a t θ ε \ typeSpace a t θ (ε + η) ⊆ U := by
    intro x ⟨hx1, hx2⟩
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0] at hx1
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ (add_pos hε0 hη0)] at hx2
    rcases mem_iUnion.1 hx1 with ⟨i, hi1, hi2⟩
    have hnot : ¬ (compLeft a t θ i + (ε + η) ≤ x ∧ x ≤ compRight a t θ i - (ε + η)) :=
      fun h ↦ hx2 (mem_iUnion.2 ⟨i, h⟩)
    rw [not_and_or] at hnot; refine mem_iUnion.2 ⟨i, ?_⟩
    rcases hnot.imp lt_of_not_ge lt_of_not_ge with hl | hr
    · exact Or.inl ⟨hi1, by linarith⟩
    · exact Or.inr ⟨by linarith, hi2⟩
  have hvol_le : volume (typeSpace a t θ ε \ typeSpace a t θ (ε + η)) ≤
      ENNReal.ofReal (2 * (preTypeCompCount a t θ : ℝ) * η) := by
    calc volume (typeSpace a t θ ε \ typeSpace a t θ (ε + η))
        ≤ volume U := measure_mono hsub
      _ ≤ ∑ i : Fin (preTypeCompCount a t θ), volume (Icc (compLeft a t θ i + ε)
            (compLeft a t θ i + ε + η) ∪ Icc (compRight a t θ i - ε - η)
            (compRight a t θ i - ε)) := (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _i : Fin (preTypeCompCount a t θ), (ENNReal.ofReal η + ENNReal.ofReal η) := by
          refine Finset.sum_le_sum fun i _ ↦ (measure_union_le _ _).trans_eq ?_
          rw [Real.volume_Icc, Real.volume_Icc,
            show compLeft a t θ i + ε + η - (compLeft a t θ i + ε) = η by ring,
            show compRight a t θ i - ε - (compRight a t θ i - ε - η) = η by ring]
      _ = ENNReal.ofReal (2 * (preTypeCompCount a t θ : ℝ) * η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le

private lemma kernelOp_iterate_mono {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) {u v : typeSpace a H.t H.θ ε → ℝ}
    (hu_meas : Measurable u) {Bu : ℝ} (hu_bdd : ∀ y, |u y| ≤ Bu)
    (hv_meas : Measurable v) {Bv : ℝ} (hv_bdd : ∀ y, |v y| ≤ Bv)
    (huv : ∀ y, u y ≤ v y) (k : ℕ) (x : typeSpace a H.t H.θ ε) :
    ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] u) x ≤
      ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] v) x := by
  induction k generalizing x with
  | zero => exact huv x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hu_k := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hu_meas hu_bdd k
    have hv_k := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hv_meas hv_bdd k
    exact kernelOp_mono (typeKernel_nonneg H ha0.le ε x)
      (integrable_typeKernel_mul H hL ha0 ha1 hε0 hu_k.1 hu_k.2 x)
      (integrable_typeKernel_mul H hL ha0 ha1 hε0 hv_k.1 hv_k.2 x) ih

private lemma kernelOp_iterate_const_mul {L : ℕ} (H : RandomIFS L) {a ε : ℝ} (c : ℝ)
    (u : typeSpace a H.t H.θ ε → ℝ) (k : ℕ) (x : typeSpace a H.t H.θ ε) :
    ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] (fun y ↦ c * u y)) x =
      c * ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] u) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] (fun y ↦ c * u y) =
        fun y ↦ c * ((kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε))^[k] u) y from
          funext ih, kernelOp_const_mul]

/-- **Lemma `\label{lem:g_1g_2}`**: for `0 < ε < epsMain H a` and a uniformly
positive bounded right eigenfunction `f` of `typeKernel H a ε`, there exist `η > 0` with
`ε + η < epsMain H a` and `C₀ > 0` such that on `W := typeSpace a H.t H.θ (ε + η)`,
`C₀ * f x < kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (if · ∈ W then f · else 0) x`
for all `x ∈ T(ε)`. -/
theorem exists_eta_kernelOp_indicator_gt {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsMain H a)
    {f : typeSpace a H.t H.θ ε → ℝ} {fMin fMax : ℝ}
    (hf_meas : Measurable f) (hfMin : 0 < fMin) (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax)
    (hf_eig :
      let μ := typeMeasure a H.t H.θ ε
      let m := typeKernel H a ε
      let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
      let hμ_pos : 0 < μ Set.univ :=
        typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let hm : IsHarrisKernel μ m :=
        isHarrisKernel_typeKernel H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      ∀ x, kernelOp μ m f x = harrisEigenvalue hμ_pos hm * f x) :
    ∃ (η C₀ : ℝ), 0 < η ∧ ε + η < epsMain H a ∧ 0 < C₀ ∧
      let W := typeSpace a H.t H.θ (ε + η)
      ∀ x : typeSpace a H.t H.θ ε,
        C₀ * f x < kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε)
          (fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) (f y) 0) x := by
  let Tε := typeSpace a H.t H.θ ε; let μ := typeMeasure a H.t H.θ ε; let m := typeKernel H a ε
  let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hθ : ∀ j, 0 < H.θ j := fun j ↦ (H.isDensity j).θ_pos
  have hε_geom : ε < epsGeom a H.t H.θ := lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1)
  have hμ_pos : 0 < μ Set.univ := typeMeasure_univ_pos H hL ha0 ha1 hε0 hε_geom
  have hm : IsHarrisKernel μ m := isHarrisKernel_typeKernel H hL ha0 ha1 hε0 hε_geom
  let ρ := harrisEigenvalue hμ_pos hm
  have hρ_pos : 0 < ρ := zero_lt_one.trans (one_lt_harrisEigenvalue H hL ha0 ha1 hr hdim hε0 hε)
  obtain ⟨x₀, hx₀⟩ := typeSpace_nonempty hL ha0 ha1 H.t hθ hε0 hε_geom
  have hfMax : 0 < fMax := lt_of_lt_of_le hfMin ((hf_b ⟨x₀, hx₀⟩).1.trans (hf_b ⟨x₀, hx₀⟩).2)
  let B := fullKernelBound H a; have hB0 : 0 ≤ B := fullKernelBound_nonneg H ha0.le
  let τ : ℝ := (preTypeCompCount a H.t H.θ : ℝ)
  have hden : 0 < 4 * B * fMax * τ + 1 := by positivity
  let η : ℝ := min ((epsMain H a - ε) / 2) ((ρ * fMin) / (4 * B * fMax * τ + 1))
  let C₀ : ℝ := (ρ * fMin) / (2 * fMax)
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos (mul_pos hρ_pos hfMin) hden)
  have hη_eps : ε + η < epsMain H a := by
    have := min_le_left ((epsMain H a - ε) / 2) ((ρ * fMin) / (4 * B * fMax * τ + 1)); linarith
  have hC₀_pos : 0 < C₀ := div_pos (mul_pos hρ_pos hfMin) (by positivity)
  refine ⟨η, C₀, hη_pos, hη_eps, hC₀_pos, fun x ↦ ?_⟩
  let W := typeSpace a H.t H.θ (ε + η)
  have hTε := measurableSet_typeSpace hL ha0 ha1 H.t hθ hε0
  have hW := measurableSet_typeSpace hL ha0 ha1 H.t hθ (add_pos hε0 hη_pos)
  let fW : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) (f y) 0
  let fD : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ Tε \ W) (Classical.propDecidable _) (f y) 0
  let indD : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ Tε \ W) (Classical.propDecidable _) 1 0
  have hf_bdd_ite : ∀ (S : Set ℝ) (y : Tε),
      |@ite ℝ (y.1 ∈ S) (Classical.propDecidable _) (f y) 0| ≤ fMax := fun S y ↦ by
    split_ifs; exacts [by rw [abs_of_nonneg (hfMin.le.trans (hf_b y).1)]; exact (hf_b y).2,
      by simpa using hfMax.le]
  have hfW_meas : Measurable fW :=
    Measurable.ite (hW.preimage measurable_subtype_coe) hf_meas measurable_const
  have hfD_meas : Measurable fD :=
    Measurable.ite ((hTε.diff hW).preimage measurable_subtype_coe) hf_meas measurable_const
  have hindD_int : Integrable indD μ := Integrable.of_bound
    (Measurable.ite ((hTε.diff hW).preimage measurable_subtype_coe)
      measurable_const measurable_const).aestronglyMeasurable
    1 (ae_of_all _ fun y ↦ by dsimp [indD]; split_ifs <;> norm_num)
  have hkernel_split : kernelOp μ m f x = kernelOp μ m fW x + kernelOp μ m fD x := by
    rw [show f = fun y ↦ fW y + fD y from funext fun y ↦ by
      dsimp [fW, fD]; by_cases hy : y.1 ∈ W
      · have : y.1 ∉ Tε \ W := fun h ↦ h.2 hy; simp [hy, this]
      · have : y.1 ∈ Tε \ W := ⟨y.2, hy⟩; simp [hy, this]]
    exact kernelOp_add (integrable_typeKernel_mul H hL ha0 ha1 hε0 hfW_meas (hf_bdd_ite W) x)
      (integrable_typeKernel_mul H hL ha0 ha1 hε0 hfD_meas (hf_bdd_ite (Tε \ W)) x)
  have hdiff_eq : ∫ y : Tε, indD y ∂μ = volume.real (Tε \ W) := by
    have h_ind : indD = fun y : Tε ↦ (Tε \ W).indicator (fun _ ↦ (1 : ℝ)) y.1 := by
      ext y; dsimp only [indD]; split_ifs with hy <;> simp [hy]
    rw [h_ind, setIntegral_eq_integral_typeMeasure hL ha0 ha1 H.t hθ hε0,
      setIntegral_indicator (hTε.diff hW), inter_eq_right.2 sdiff_subset,
      setIntegral_const, smul_eq_mul, mul_one]
  have hdiff_le : kernelOp μ m fD x ≤ (B * fMax) * (2 * τ * η) := by
    have hpt : ∀ y : Tε, m x y * fD y ≤ (B * fMax) * indD y := fun y ↦ by
      dsimp [fD, indD]; split_ifs with hy
      · rw [mul_one]; exact mul_le_mul (typeKernel_le_fullKernelBound H ha0.le ε x y)
          (hf_b y).2 (hfMin.le.trans (hf_b y).1) hB0
      · simp
    calc kernelOp μ m fD x = ∫ y : Tε, m x y * fD y ∂μ := kernelOp_apply μ m fD x
      _ ≤ ∫ y : Tε, (B * fMax) * indD y ∂μ :=
          integral_mono (integrable_typeKernel_mul H hL ha0 ha1 hε0 hfD_meas
            (hf_bdd_ite (Tε \ W)) x) (hindD_int.const_mul _) hpt
      _ = (B * fMax) * volume.real (Tε \ W) := by rw [integral_const_mul, hdiff_eq]
      _ ≤ (B * fMax) * (2 * τ * η) := mul_le_mul_of_nonneg_left
          (volume_real_typeSpace_sdiff_le hL ha0 ha1 H.t hθ hε0 hη_pos) (mul_nonneg hB0 hfMax.le)
  have hη_bound : (B * fMax) * (2 * τ * η) < ρ * fMin / 2 := by
    have := (le_div_iff₀ hden).1 (min_le_right ((epsMain H a - ε) / 2)
      ((ρ * fMin) / (4 * B * fMax * τ + 1))); linarith
  have hC₀_le : C₀ * f x ≤ ρ * fMin / 2 := (mul_le_mul_of_nonneg_left (hf_b x).2
    hC₀_pos.le).trans_eq (by dsimp [C₀]; field_simp [hfMax.ne'])
  have hρ_le : ρ * fMin ≤ kernelOp μ m f x := by
    rw [hf_eig x]; exact mul_le_mul_of_nonneg_left (hf_b x).1 hρ_pos.le
  linarith

/-- Iterated operator lower bound and supercritical expectation threshold
(`Corollary \label{lem:find_r}`) deduced from a strict eigenfunction lower bound on
`W = typeSpace a H.t H.θ (ε + η)`. -/
theorem iterate_indicator_ge_of_kernelOp_indicator_gt {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsMain H a)
    {η C₀ : ℝ} (hη0 : 0 < η) (_hη_lt : ε + η < epsMain H a) (hC₀ : 0 < C₀)
    {f : typeSpace a H.t H.θ ε → ℝ} {fMin fMax : ℝ}
    (hf_meas : Measurable f) (hfMin : 0 < fMin) (hf_b : ∀ x, fMin ≤ f x ∧ f x ≤ fMax)
    (hf_eig :
      let μ := typeMeasure a H.t H.θ ε
      let m := typeKernel H a ε
      let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
      let hμ_pos : 0 < μ Set.univ :=
        typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let hm : IsHarrisKernel μ m :=
        isHarrisKernel_typeKernel H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      ∀ x, kernelOp μ m f x = harrisEigenvalue hμ_pos hm * f x)
    (hstep :
      let W := typeSpace a H.t H.θ (ε + η)
      ∀ x : typeSpace a H.t H.θ ε,
        C₀ * f x < kernelOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε)
          (fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) (f y) 0) x) :
    let Tε := typeSpace a H.t H.θ ε
    let W := typeSpace a H.t H.θ (ε + η)
    let μ := typeMeasure a H.t H.θ ε
    let m := typeKernel H a ε
    let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
    let hμ_pos : 0 < μ Set.univ :=
      typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
    let hm : IsHarrisKernel μ m :=
      isHarrisKernel_typeKernel H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
    let ρ := harrisEigenvalue hμ_pos hm
    (∀ (n : ℕ), 1 ≤ n → ∀ x : Tε,
      (C₀ * fMin / fMax) * ρ ^ (n - 1) <
        ((kernelOp μ m)^[n] (fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) 1 0)) x) ∧
    (∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, r ≤ n → ∀ x : Tε,
      6 * (L : ℝ) < ∫ ω, (survivingBranchCount H ω Tε n x.1 W : ℝ) ∂H.probMeasure) := by
  dsimp only
  let Tε := typeSpace a H.t H.θ ε; let W := typeSpace a H.t H.θ (ε + η)
  let μ := typeMeasure a H.t H.θ ε; let m := typeKernel H a ε
  let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hθ : ∀ j, 0 < H.θ j := fun j ↦ (H.isDensity j).θ_pos
  have hε_geom : ε < epsGeom a H.t H.θ := lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1)
  have hμ_pos : 0 < μ Set.univ := typeMeasure_univ_pos H hL ha0 ha1 hε0 hε_geom
  have hm : IsHarrisKernel μ m := isHarrisKernel_typeKernel H hL ha0 ha1 hε0 hε_geom
  let ρ := harrisEigenvalue hμ_pos hm
  have hρ_gt : 1 < ρ := one_lt_harrisEigenvalue H hL ha0 ha1 hr hdim hε0 hε
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
  obtain ⟨x₀, hx₀⟩ := typeSpace_nonempty hL ha0 ha1 H.t hθ hε0 hε_geom
  have hfMax : 0 < fMax := lt_of_lt_of_le hfMin ((hf_b ⟨x₀, hx₀⟩).1.trans (hf_b ⟨x₀, hx₀⟩).2)
  have hW_meas : MeasurableSet W := measurableSet_typeSpace hL ha0 ha1 H.t hθ (add_pos hε0 hη0)
  have hW_sub : W ⊆ Tε := typeSpace_subset_typeSpace_of_add hL ha0 ha1 H.t hθ hε0 hη0
  let fW : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) (f y) 0
  let gW : Tε → ℝ := fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) 1 0
  have hfW_meas : Measurable fW :=
    Measurable.ite (hW_meas.preimage measurable_subtype_coe) hf_meas measurable_const
  have hgW_meas : Measurable gW :=
    Measurable.ite (hW_meas.preimage measurable_subtype_coe) measurable_const measurable_const
  have hf_bdd : ∀ y, |f y| ≤ fMax := fun y ↦ by
    rw [abs_of_nonneg (hfMin.le.trans (hf_b y).1)]; exact (hf_b y).2
  have hfW_bdd : ∀ y, |fW y| ≤ fMax := fun y ↦ by
    dsimp [fW]; split_ifs; exacts [hf_bdd y, by simpa using hfMax.le]
  have hgW_bdd : ∀ y, |gW y| ≤ 1 := fun y ↦ by dsimp [gW]; split_ifs <;> norm_num
  have hsupp_pos : ∀ x : Tε, 0 < μ (Function.support (m x)) := fun x ↦ by
    by_contra hle; have h0 : μ (Function.support (m x)) = 0 := le_antisymm (not_lt.1 hle) zero_le
    have hmf0 : μ (Function.support fun y ↦ m x y * f y) = 0 :=
      measure_mono_null (t := Function.support (m x))
        (fun y (hy : m x y * f y ≠ 0) (hmx : m x y = 0) ↦ hy (by simp [hmx])) h0
    have hint_pos : 0 < ∫ y : Tε, m x y * f y ∂μ := by
      rw [← kernelOp_apply, hf_eig x]
      exact mul_pos hρ_pos (lt_of_lt_of_le hfMin (hf_b x).1)
    have := (integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (typeKernel_nonneg H ha0.le ε x y) (hfMin.le.trans (hf_b y).1))
      (integrable_typeKernel_mul H hL ha0 ha1 hε0 hf_meas hf_bdd x)).1 hint_pos
    exact this.ne' hmf0
  have hpos_iter : ∀ {g : Tε → ℝ} {Bg : ℝ}, Measurable g → (∀ y, |g y| ≤ Bg) →
      (∀ y, 0 < g y) → ∀ (k : ℕ) (x : Tε), 0 < ((kernelOp μ m)^[k] g) x := by
    intro g Bg hg_m hg_b hg_pos k
    induction k with
    | zero => exact hg_pos
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', kernelOp_apply]
      have hgk := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hg_m hg_b k
      rw [integral_pos_iff_support_of_nonneg
        (fun y ↦ mul_nonneg (typeKernel_nonneg H ha0.le ε x y) (ih y).le)
        (integrable_typeKernel_mul H hL ha0 ha1 hε0 hgk.1 hgk.2 x)]
      refine lt_of_lt_of_le (hsupp_pos x) (measure_mono fun y (hy : m x y ≠ 0)
        (h0 : m x y * _ = 0) ↦ hy ((mul_eq_zero.1 h0).resolve_right (ih y).ne'))
  have hf_iter : ∀ (k : ℕ) (x : Tε), ((kernelOp μ m)^[k] f) x = ρ ^ k * f x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply',
        show (kernelOp μ m)^[k] f = fun y ↦ ρ ^ k * f y from funext ih,
        kernelOp_const_mul, hf_eig x, pow_succ']; ring
  have hadd_iter : ∀ {u v : Tε → ℝ} {Bu Bv : ℝ}, Measurable u → (∀ y, |u y| ≤ Bu) →
      Measurable v → (∀ y, |v y| ≤ Bv) → ∀ (k : ℕ) (x : Tε),
      ((kernelOp μ m)^[k] (fun y ↦ u y + v y)) x =
        ((kernelOp μ m)^[k] u) x + ((kernelOp μ m)^[k] v) x := by
    intro u v Bu Bv hu_m hu_b hv_m hv_b k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; have huk := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hu_m hu_b k
      have hvk := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hv_m hv_b k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (kernelOp μ m) k u,
        Function.iterate_succ_apply' (kernelOp μ m) k v,
        show (kernelOp μ m)^[k] (fun y ↦ u y + v y) =
          fun y ↦ ((kernelOp μ m)^[k] u) y + ((kernelOp μ m)^[k] v) y from funext ih]
      exact kernelOp_add (integrable_typeKernel_mul H hL ha0 ha1 hε0 huk.1 huk.2 x)
        (integrable_typeKernel_mul H hL ha0 ha1 hε0 hvk.1 hvk.2 x)
  have hfW_iter_gt : ∀ (k : ℕ) (x : Tε), C₀ * ρ ^ k * f x < ((kernelOp μ m)^[k + 1] fW) x := by
    intro k x; have h1 := meas_bdd_kernelOp_iterate H hL ha0 ha1 hε0 hfW_meas hfW_bdd 1
    let d : Tε → ℝ := fun y ↦ kernelOp μ m fW y - C₀ * f y
    have hd_pos : ∀ y, 0 < d y := fun y ↦ sub_pos.2 (hstep y)
    have hd_meas : Measurable d := h1.1.sub (hf_meas.const_mul C₀)
    have hd_bdd : ∀ y, |d y| ≤
        fMax * (fullKernelBound H a * μ.real Set.univ) ^ 1 + |C₀| * fMax := fun y ↦
      (abs_sub _ _).trans (add_le_add (h1.2 y) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bdd y) (abs_nonneg _)))
    have hsplit : ((kernelOp μ m)^[k + 1] fW) x =
        ((kernelOp μ m)^[k] (fun y ↦ C₀ * f y)) x + ((kernelOp μ m)^[k] d) x := by
      rw [Function.iterate_succ_apply, ← Function.iterate_one (kernelOp μ m),
        show (kernelOp μ m)^[1] fW = fun y ↦ C₀ * f y + d y from funext fun y ↦ by simp [d]]
      exact hadd_iter (hf_meas.const_mul C₀) (fun y ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bdd y) (abs_nonneg _))
        hd_meas hd_bdd k x
    rw [hsplit, kernelOp_iterate_const_mul, hf_iter]
    linarith [hpos_iter hd_meas hd_bdd hd_pos k x]
  have hpart1 : ∀ (n : ℕ), 1 ≤ n → ∀ x : Tε,
      (C₀ * fMin / fMax) * ρ ^ (n - 1) < ((kernelOp μ m)^[n] gW) x := by
    intro n hn x; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
    have hfgW_bdd : ∀ y : Tε, |fMax * gW y| ≤ fMax := fun y ↦ by
      rw [abs_mul, abs_of_pos hfMax]; exact mul_le_of_le_one_right hfMax.le (hgW_bdd y)
    have hupper := kernelOp_iterate_mono H hL ha0 ha1 hε0 hfW_meas hfW_bdd
      (hgW_meas.const_mul fMax) hfgW_bdd
      (fun y ↦ by dsimp [fW, gW]; split_ifs; exacts [by simpa using (hf_b y).2, by simp]) (k + 1) x
    rw [kernelOp_iterate_const_mul] at hupper
    have hfx : C₀ * ρ ^ k * fMin ≤ C₀ * ρ ^ k * f x := mul_le_mul_of_nonneg_left (hf_b x).1
      (mul_nonneg hC₀.le (pow_nonneg hρ_pos.le k))
    have hlo : C₀ * fMin * ρ ^ k < fMax * ((kernelOp μ m)^[k + 1] gW) x :=
      lt_of_le_of_lt (by linarith) ((hfW_iter_gt k x).trans_le hupper)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hfMax]; linarith
  refine ⟨hpart1, ?_⟩
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (((tendsto_pow_atTop_atTop_of_one_lt
    hρ_gt).const_mul_atTop (div_pos (mul_pos hC₀ hfMin) hfMax) |> tendsto_atTop.1)
    (6 * (L : ℝ) + 1))
  refine ⟨k₀ + 1, by omega, fun n hn x ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlt : 6 * (L : ℝ) < (C₀ * fMin / fMax) * ρ ^ (m' + (k₀ + 1) - 1) :=
    lt_of_lt_of_le (by linarith) (hk₀ _ (by omega))
  have heq_exp :=
    integral_survivingBranchCount_eq H hL ha0 ha1 hr hε0 hε_geom hW_meas hW_sub x (m' + k₀)
  rw [show m' + k₀ + 1 = m' + (k₀ + 1) by omega] at heq_exp
  exact lt_of_lt_of_le hlt ((hpart1 (m' + (k₀ + 1)) (by omega) x).le.trans_eq heq_exp.symm)

/-- **Corollary `\label{lem:find_r}`**: for a homogeneous RIFS `H` with `0 < L`,
`0 < a < 1`, `1 < H.simDim`, and `0 < ε < epsMain H a`, there exist `η > 0`
(`ε + η < epsMain H a`), eigenfunction constants `C₀, fMin, fMax > 0`, and `r ≥ 1` such that for
`W := typeSpace a H.t H.θ (ε + η)`:
1. `(C₀ * fMin / fMax) * ρ ^ (n - 1) < ((kernelOp μ m)^[n] 1_W) x` for all `n ≥ 1` and `x ∈ T(ε)`;
2. `6 * L < 𝔼[survivingBranchCount H · T(ε) n x W]` for all `n ≥ r` and `x ∈ T(ε)`. -/
theorem exists_r_iterate_indicator_gt {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsMain H a) :
    ∃ (η C₀ fMin fMax : ℝ) (r : ℕ),
      0 < η ∧ ε + η < epsMain H a ∧ 0 < C₀ ∧ 0 < fMin ∧ fMin ≤ fMax ∧ 1 ≤ r ∧
      let Tε := typeSpace a H.t H.θ ε
      let W := typeSpace a H.t H.θ (ε + η)
      let μ := typeMeasure a H.t H.θ ε
      let m := typeKernel H a ε
      let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
      let hμ_pos : 0 < μ Set.univ :=
        typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let hm : IsHarrisKernel μ m :=
        isHarrisKernel_typeKernel H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let ρ := harrisEigenvalue hμ_pos hm
      (∀ (n : ℕ), 1 ≤ n → ∀ x : Tε,
        (C₀ * fMin / fMax) * ρ ^ (n - 1) <
          ((kernelOp μ m)^[n] (fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) 1 0)) x) ∧
      (∀ (n : ℕ), r ≤ n → ∀ x : Tε,
        6 * (L : ℝ) < ∫ ω, (survivingBranchCount H ω Tε n x.1 W : ℝ) ∂H.probMeasure) := by
  have hmain := (main_lemma_typeSpace H hL ha0 ha1 hr hdim).2.2.1 ε hε0 hε
  obtain ⟨-, -, -, f, _, fMin, fMax, hf_cont, hfMin, hf_b, hf_eig, -, -⟩ := hmain
  have hθ : ∀ j, 0 < H.θ j := fun j ↦ (H.isDensity j).θ_pos
  have hε_geom : ε < epsGeom a H.t H.θ := lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1)
  obtain ⟨x₀, hx₀⟩ := typeSpace_nonempty hL ha0 ha1 H.t hθ hε0 hε_geom
  have hf_le : fMin ≤ fMax := (hf_b ⟨x₀, hx₀⟩).1.trans (hf_b ⟨x₀, hx₀⟩).2
  obtain ⟨η, C₀, hη0, hη_lt, hC₀, hstep⟩ :=
    exists_eta_kernelOp_indicator_gt H hL ha0 ha1 hr hdim hε0 hε hf_cont.measurable hfMin hf_b
      hf_eig
  obtain ⟨hpart1, r, hr1, hpart2⟩ :=
    iterate_indicator_ge_of_kernelOp_indicator_gt H hL ha0 ha1 hr hdim hε0 hε hη0 hη_lt hC₀
      hf_cont.measurable hfMin hf_b hf_eig hstep
  exact ⟨η, C₀, fMin, fMax, r, hη0, hη_lt, hC₀, hfMin, hf_le, hr1, hpart1, hpart2⟩

end SupercriticalBranching

end Papers.arxiv_2305_00246

end
