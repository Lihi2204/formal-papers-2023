module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.BiologicalRulesSmall
public import Papers.arxiv_2305_13766.VanHamPreservation

import Mathlib.Tactic

/-!
# Structural Classification `(S)` of Multivalued Regulatory Rules (`arXiv:2305.13766`)

Formalizes Section 4.2 of Remy–Ruet (`arXiv:2305.13766`),
analyzing multivalued regulatory rules of structure `(S)`, where a single distinguished regulator
`i₀` separates levels `1` and `2` against an `i₀`-independent context predicate `φ`:

- **Situation (a) (`structureS_conj_isMixedNC`)**: when `i₀` enters via a single threshold segment
  `S₀` (and `S₀ᶜ`) and `φ` is a conjunction of single-threshold segment conditions over all other
  regulators, `f` is multivalued nested canalizing (`IsMixedNC`), hence SNC, WNC, and
  Booleanized NC.
- **Situation (b) (`structureS_conj_multivalued_snc_not_nc`)**: when `φ` is a conjunction of
  segment conditions and `i₀` takes three distinct outputs `{0, 1, 2}` on `φ`, `f` is SNC, WNC,
  and Booleanized NC, yet fails multivalued NC (`¬ IsMixedNC`).
- **Situation (c) (`structureS_disj_not_wnc`, `structureS_disj_booleanize_isPartialNC`)**: when
  `φ` is a conjunction-disjunction condition containing an `∨`-switch on at least two context
  variables, `f` fails WNC (hence SNC and NC), yet both Van Ham Booleanized threshold components
  remain partial nested canalizing (`BooleanFunction.IsPartialNestedCanalizing` on `admissibleSet`).
- **Concrete biological witnesses**: `hasStructureS_e2f3Rule` (Situation (a)),
  `hasStructureS_stat92eRule` (Situation (b)), and `hasStructureS_il4rRule` (Situation (c)).

## Main declarations

- `HasStructureS`, `IsStructureS`: structural pattern `(S)` (`HasStructureS f i₀ B₁ B₂ φ` and
  existential `IsStructureS f`).
- `isSegment_compl`, `isSegment_vanHamBit`: complement invariance and single-bit Van Ham
  representation of segments `IsSegment`.
- `structureS_conj_isMixedNC`: Situation (a) sufficiency theorem.
- `structureS_conj_isSoftlyNestedCanalizing`, `structureS_conj_multivalued_snc_not_nc`:
  Situation (b) SNC-not-NC theorem.
- `structureS_disj_not_wnc`, `structureS_disj_booleanize_isPartialNC`: Situation (c) theorem.
- `hasStructureS_e2f3Rule`, `hasStructureS_stat92eRule`, `hasStructureS_il4rRule`: concrete rule
  instantiations.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{structureS}` & `\label{C1}` (lines 549–567): `HasStructureS`, `IsStructureS`,
  `structureS_conj_isMixedNC`, `structureS_conj_multivalued_snc_not_nc`,
  `structureS_disj_not_wnc`, `structureS_disj_booleanize_isPartialNC`, and the biological
  examples `E2F3`, `Stat92E`, and `IL4R`.

## Formalization Notes

None in this module (complete 48-rule classification and discrepancies are formalized in
`StructureSAllRules.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Definition and Basic Properties of Structure `(S)` -/

section StructureSDef

/-- Structural pattern `(S)`: variable `i₀` determines values `1` (`x i₀ ∈ B₁`) and `2`
(`x i₀ ∈ B₂`) on disjoint subsets `B₁, B₂` whenever the `i₀`-independent context `φ` holds, and
value `0` otherwise. -/
def HasStructureS {n : ℕ} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → Fin 3)
    (i₀ : Fin n) (B₁ B₂ : Finset (Fin (k i₀)))
    (φ : ((i : Fin n) → Fin (k i)) → Prop) : Prop :=
  Disjoint B₁ B₂ ∧
  (∀ x u, φ (Function.update x i₀ u) ↔ φ x) ∧
  (∀ x, (f x = 1 ↔ x i₀ ∈ B₁ ∧ φ x) ∧ (f x = 2 ↔ x i₀ ∈ B₂ ∧ φ x))

/-- Definitional unfolding of `MultivaluedFunction.HasStructureS`. -/
lemma hasStructureS_def {n : ℕ} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → Fin 3)
    (i₀ : Fin n) (B₁ B₂ : Finset (Fin (k i₀)))
    (φ : ((i : Fin n) → Fin (k i)) → Prop) :
    HasStructureS f i₀ B₁ B₂ φ =
      (Disjoint B₁ B₂ ∧
      (∀ x u, φ (Function.update x i₀ u) ↔ φ x) ∧
      (∀ x, (f x = 1 ↔ x i₀ ∈ B₁ ∧ φ x) ∧ (f x = 2 ↔ x i₀ ∈ B₂ ∧ φ x))) := rfl

/-- Characterization of `MultivaluedFunction.HasStructureS`. -/
@[simp, grind =]
lemma hasStructureS_iff {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    {i₀ : Fin n} {B₁ B₂ : Finset (Fin (k i₀))}
    {φ : ((i : Fin n) → Fin (k i)) → Prop} :
    HasStructureS f i₀ B₁ B₂ φ ↔
      Disjoint B₁ B₂ ∧
      (∀ x u, φ (Function.update x i₀ u) ↔ φ x) ∧
      (∀ x, (f x = 1 ↔ x i₀ ∈ B₁ ∧ φ x) ∧ (f x = 2 ↔ x i₀ ∈ B₂ ∧ φ x)) := Iff.rfl

/-- Characterization of when a rule of structure `(S)` evaluates to `0`. -/
lemma HasStructureS.eval_zero_iff {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} {i₀ : Fin n}
    {B₁ B₂ : Finset (Fin (k i₀))} {φ : ((i : Fin n) → Fin (k i)) → Prop}
    (hf : HasStructureS f i₀ B₁ B₂ φ) (x : (i : Fin n) → Fin (k i)) :
    f x = 0 ↔ (x i₀ ∉ B₁ ∧ x i₀ ∉ B₂) ∨ ¬ φ x := by
  have h12 := hf.2.2 x
  have hne : f x = 0 ↔ ¬ (f x = 1) ∧ ¬ (f x = 2) := by
    obtain ⟨v, hv⟩ : ∃ v : Fin 3, v = f x := ⟨_, rfl⟩
    rw [← hv]; fin_cases v <;> simp
  rw [hne, h12.1, h12.2]
  tauto

/-- A multivalued rule `f : ((i : Fin n) → Fin (k i)) → Fin 3` satisfies structure `(S)` if
there exist `i₀`, `B₁`, `B₂`, and `φ` witnessing `HasStructureS f i₀ B₁ B₂ φ`. -/
def IsStructureS {n : ℕ} {k : Fin n → ℕ} (f : ((i : Fin n) → Fin (k i)) → Fin 3) : Prop :=
  ∃ i₀ B₁ B₂ φ, HasStructureS f i₀ B₁ B₂ φ

/-- Definitional unfolding of `MultivaluedFunction.IsStructureS`. -/
lemma isStructureS_def {n : ℕ} {k : Fin n → ℕ} (f : ((i : Fin n) → Fin (k i)) → Fin 3) :
    IsStructureS f = (∃ i₀ B₁ B₂ φ, HasStructureS f i₀ B₁ B₂ φ) := rfl

/-- Existential characterization of `MultivaluedFunction.IsStructureS`. -/
lemma isStructureS_iff {n : ℕ} {k : Fin n → ℕ} {f : ((i : Fin n) → Fin (k i)) → Fin 3} :
    IsStructureS f ↔ ∃ i₀ B₁ B₂ φ, HasStructureS f i₀ B₁ B₂ φ := Iff.rfl

/-- Helper refuting `HasStructureS f i₀ B₁ B₂ φ` when `x` and `y` share coordinate `i₀` yet
evaluate to `1` and `2`. -/
lemma HasStructureS.false_of_eq_one_two {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} {i₀ : Fin n}
    {B₁ B₂ : Finset (Fin (k i₀))} {φ : ((i : Fin n) → Fin (k i)) → Prop}
    (hf : HasStructureS f i₀ B₁ B₂ φ) {x y : (i : Fin n) → Fin (k i)}
    (hxy : x i₀ = y i₀) (hx : f x = 1) (hy : f y = 2) : False := by
  have hx1 := ((hf.2.2 x).1.mp hx).1
  have hy2 := ((hf.2.2 y).2.mp hy).1
  exact Finset.disjoint_left.mp hf.1 hx1 (hxy ▸ hy2)

/-- Helper refuting `HasStructureS f i₀ B₁ B₂ φ` from a `1`/`2`/`0` cross witness on `(x, y, z)`.
-/
lemma HasStructureS.false_of_cross {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} {i₀ : Fin n}
    {B₁ B₂ : Finset (Fin (k i₀))} {φ : ((i : Fin n) → Fin (k i)) → Prop}
    (hf : HasStructureS f i₀ B₁ B₂ φ) {x y z : (i : Fin n) → Fin (k i)}
    (hzx : z i₀ = x i₀) (hzy : ∀ j ≠ i₀, z j = y j)
    (hx : f x = 1) (hy : f y = 2) (hz : f z = 0) : False := by
  have hx1 := ((hf.2.2 x).1.mp hx).1
  have hyφ := ((hf.2.2 y).2.mp hy).2
  have hz_upd : z = Function.update y i₀ (x i₀) := funext fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa using hzx
    · simpa [hj] using hzy j hj
  have hzφ : φ z := by
    rw [hz_upd]
    exact (hf.2.1 y (x i₀)).mpr hyφ
  have hz1 : f z = 1 := (hf.2.2 z).1.mpr ⟨hzx ▸ hx1, hzφ⟩
  rw [hz] at hz1
  exact absurd hz1 (by decide)

end StructureSDef

/-! ### Segment Complements and Van Ham Bits -/

section SegmentHelpers

/-- The complement `Sᶜ` of any segment `S` in `Fin m` is again a segment. -/
theorem isSegment_compl {m : ℕ} {S : Finset (Fin m)} (hS : IsSegment S) : IsSegment Sᶜ := by
  rw [isSegment_iff] at hS ⊢
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := isSegment_compl_nonempty ((isSegment_iff S).mpr hS)
    exact ⟨y, Finset.mem_compl.mpr hy⟩
  · intro hcompl
    apply hS.1.ne_empty
    ext z
    have hz := Finset.mem_compl.mp (hcompl ▸ Finset.mem_univ z)
    simp [hz]
  · rcases hS.2.2 with ⟨u, hu⟩ | ⟨l, hl⟩
    · have hu_lt : u.1 < m - 1 := by
        by_contra hge
        apply hS.2.1
        ext z
        have hzm := z.2
        simp only [hu, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
        omega
      refine Or.inr ⟨⟨u.1 + 1, by omega⟩, ?_⟩
      ext z
      simp only [Finset.mem_compl, hu, Finset.mem_Iic, Finset.mem_Ici, Fin.le_def]
      omega
    · have hl_pos : 0 < l.1 := by
        by_contra hle
        apply hS.2.1
        ext z
        simp only [hl, Finset.mem_Ici, Fin.le_def, Finset.mem_univ, iff_true]
        omega
      refine Or.inl ⟨⟨l.1 - 1, by have := l.2; omega⟩, ?_⟩
      ext z
      simp only [Finset.mem_compl, hl, Finset.mem_Ici, Finset.mem_Iic, Fin.le_def]
      omega

/-- Every segment condition `x i ∈ S` on coordinate `i` coincides with fixing a single Van Ham
thermometer bit `(i, idx)` to a Boolean value `v`. -/
theorem isSegment_vanHamBit {n : ℕ} (k : Fin n → ℕ) (i : Fin n) {S : Finset (Fin (k i))}
    (hS : IsSegment S) :
    ∃ (idx : Fin (k i - 1)) (v : Bool),
      ∀ x : (j : Fin n) → Fin (k j), x i ∈ S ↔ vanHamMap k x ⟨i, idx⟩ = v := by
  have hS' := (isSegment_iff S).mp hS
  rcases hS'.2.2 with ⟨u, hu⟩ | ⟨l, hl⟩
  · have hu_lt : u.1 < k i - 1 := by
      by_contra hge
      apply hS'.2.1
      ext z
      have hzk := z.2
      simp only [hu, Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
      omega
    refine ⟨⟨u.1, hu_lt⟩, false, fun x ↦ ?_⟩
    rw [hu, Finset.mem_Iic, Fin.le_def, vanHamMap_apply, vanHamBit_eq_false_iff]
  · have hl_pos : 0 < l.1 := by
      by_contra hle
      apply hS'.2.1
      ext z
      simp only [hl, Finset.mem_Ici, Fin.le_def, Finset.mem_univ, iff_true]
      omega
    refine ⟨⟨l.1 - 1, by have := l.2; omega⟩, true, fun x ↦ ?_⟩
    rw [hl, Finset.mem_Ici, Fin.le_def, vanHamMap_apply, vanHamBit_eq_true_iff]
    change l.1 ≤ (x i).1 ↔ l.1 - 1 + 1 ≤ (x i).1
    omega

end SegmentHelpers

/-! ### Situation (a): Conjunctive Segment Context with Single-Threshold Regulator -/

section SituationA

private def castFinset {m₁ m₂ : ℕ} (h : m₁ = m₂) (S : Finset (Fin m₁)) : Finset (Fin m₂) :=
  h ▸ S

private lemma isSegment_castFinset {m₁ m₂ : ℕ} (h : m₁ = m₂) {S : Finset (Fin m₁)}
    (hS : IsSegment S) : IsSegment (castFinset h S) := by
  subst h; exact hS

private lemma mem_castFinset_iff {m₁ m₂ : ℕ} (h : m₁ = m₂) (S : Finset (Fin m₁)) (y : Fin m₂) :
    y ∈ castFinset h S ↔ ⟨y.1, h.symm ▸ y.2⟩ ∈ S := by
  subst h; rfl

/-- **Situation (a)** of Section 4.2: if `f` has structure `(S)` at `i₀`
with complementary segment thresholds `S₀` and `S₀ᶜ`, and the context `φ x` is a conjunction
`∀ i ≠ i₀, x i ∈ A i` of segment conditions on every other coordinate, then `f` is multivalued
nested canalizing (`IsMixedNC`), hence also SNC, WNC, and Booleanized NC. -/
theorem structureS_conj_isMixedNC {n : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (S₀ : Finset (Fin (k i₀))) (hS₀ : IsSegment S₀)
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ≠ i₀, IsSegment (A i))
    (hf : HasStructureS f i₀ S₀ S₀ᶜ (fun x ↦ ∀ i ≠ i₀, x i ∈ A i)) :
    IsMixedNC hn f := by
  rw [isMixedNC_iff]
  let r_last : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ r_last
  have hσ_last : σ r_last = i₀ := Equiv.swap_apply_right i₀ r_last
  have hσ_ne : ∀ r : Fin n, r ≠ r_last → σ r ≠ i₀ := fun r hr h ↦
    hr (σ.injective (h.trans hσ_last.symm))
  let A' : (r : Fin n) → Finset (Fin (k (σ r))) := fun r ↦
    if hr : r = r_last then castFinset (congrArg k (hr ▸ hσ_last).symm) S₀ else (A (σ r))ᶜ
  let c : Fin (n + 1) → Fin 3 := fun r ↦
    if r.1 < n - 1 then 0 else if r.1 = n - 1 then 1 else 2
  have hc_ne : c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ := by
    dsimp only [c]; split_ifs <;> first | exact (by decide) | omega
  refine ⟨σ, A', c, ?_⟩
  rw [isMixedNCWith_def]
  refine ⟨fun r ↦ ?_, hc_ne, fun x ↦ ⟨fun r hprev hr ↦ ?_, fun hall ↦ ?_⟩⟩
  · dsimp only [A']; split_ifs with hrl
    · exact isSegment_castFinset _ hS₀
    · exact isSegment_compl (hA (σ r) (hσ_ne r hrl))
  · by_cases hrl : r = r_last
    · have hφ : ∀ i ≠ i₀, x i ∈ A i := fun i hi ↦ by
        obtain ⟨j, rfl⟩ := σ.surjective i
        have hj_ne : j ≠ r_last := fun hj ↦ hi (hσ_last ▸ congrArg σ hj)
        have hj_lt : j < r_last := lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [r_last]; omega)) hj_ne
        have hmiss := hprev j (hrl ▸ hj_lt)
        dsimp only [A'] at hmiss
        split_ifs at hmiss with hjh
        · exact absurd hjh hj_ne
        · rw [Finset.mem_compl, not_not] at hmiss; exact hmiss
      have hxS : x i₀ ∈ S₀ := by
        have hri : σ r = i₀ := hrl ▸ hσ_last
        have hr' : x (σ r) ∈ castFinset (congrArg k (hrl ▸ hσ_last).symm) S₀ := by
          simpa [A', hrl] using hr
        rw [mem_castFinset_iff] at hr'
        have hxi : (⟨(x (σ r)).1, hri ▸ (x (σ r)).2⟩ : Fin (k i₀)) = x i₀ :=
          Fin.ext (congrArg (fun j ↦ (x j).1) hri)
        exact hxi ▸ hr'
      have hc1 : c r.castSucc = 1 := by
        have heq : r.1 = n - 1 := congrArg Fin.val hrl
        dsimp [c]; split_ifs <;> first | rfl | omega
      rw [hc1]
      exact (hf.2.2 x).1.mpr ⟨hxS, hφ⟩
    · have hne_i₀ : σ r ≠ i₀ := hσ_ne r hrl
      have hnotA : x (σ r) ∉ A (σ r) := by
        have hr' : x (σ r) ∈ (A (σ r))ᶜ := by simpa [A', hrl] using hr
        exact Finset.mem_compl.mp hr'
      have hnφ : ¬ (∀ i ≠ i₀, x i ∈ A i) := fun h ↦ hnotA (h (σ r) hne_i₀)
      have hc0 : c r.castSucc = 0 := by
        have hlt : r.1 < n - 1 := by
          have := r.2; have : r.1 ≠ n - 1 := fun heq ↦ hrl (Fin.ext heq); omega
        simp only [c, Fin.val_castSucc, hlt, ↓reduceIte]
      rw [hc0]
      exact (hf.eval_zero_iff x).mpr (Or.inr hnφ)
  · have hφ : ∀ i ≠ i₀, x i ∈ A i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ := σ.surjective i
      have hj_ne : j ≠ r_last := fun hj ↦ hi (hσ_last ▸ congrArg σ hj)
      have hmiss := hall j
      dsimp only [A'] at hmiss
      split_ifs at hmiss with hjh
      · exact absurd hjh hj_ne
      · rw [Finset.mem_compl, not_not] at hmiss; exact hmiss
    have hxS : x i₀ ∈ S₀ᶜ := by
      have hmiss : x (σ r_last) ∉ castFinset (congrArg k hσ_last.symm) S₀ := by
        simpa [A'] using hall r_last
      rw [mem_castFinset_iff] at hmiss
      rw [Finset.mem_compl]
      intro hmem
      apply hmiss
      have hxi : (⟨(x (σ r_last)).1, hσ_last ▸ (x (σ r_last)).2⟩ : Fin (k i₀)) = x i₀ :=
        Fin.ext (congrArg (fun j ↦ (x j).1) hσ_last)
      exact hxi ▸ hmem
    have hc2 : c ⟨n, by omega⟩ = 2 := by
      dsimp [c]; split_ifs <;> first | rfl | omega
    rw [hc2]
    exact (hf.2.2 x).2.mpr ⟨hxS, hφ⟩

end SituationA

/-! ### Situation (b): Conjunctive Segment Context with Multivalued Regulator -/

section SituationB

private def IsBoxInterval (s : Finset ℤ) : Prop :=
  s.Nonempty ∧ ∀ x y z : ℤ, x ∈ s → z ∈ s → x ≤ y → y ≤ z → y ∈ s

private lemma isBoxInterval_intRange {m : ℕ} (hm : 0 < m) : IsBoxInterval (intRange m) := by
  refine ⟨intRange_nonempty hm, fun x y z hx hz hxy hyz ↦ ?_⟩
  rw [mem_intRange_iff] at hx hz ⊢
  omega

private lemma isBoxInterval_erase_ext {s : Finset ℤ} (hs : IsBoxInterval s) (h2 : 2 ≤ s.card)
    {a : ℤ} (hext : a = s.min' hs.1 ∨ a = s.max' hs.1) : IsBoxInterval (s.erase a) := by
  have hm : a ∈ s := hext.elim (fun h ↦ h ▸ Finset.min'_mem _ hs.1)
    (fun h ↦ h ▸ Finset.max'_mem _ hs.1)
  have hne : (s.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
  refine ⟨hne, fun x y z hx hz hxy hyz ↦ ?_⟩
  rw [Finset.mem_erase] at hx hz ⊢
  refine ⟨fun hy ↦ ?_, hs.2 x y z hx.2 hz.2 hxy hyz⟩
  subst hy
  rcases hext with rfl | rfl
  · exact hx.1 (le_antisymm hxy (Finset.min'_le _ _ hx.2))
  · exact hz.1 (le_antisymm (Finset.le_max' _ _ hz.2) hyz)

private lemma isSoftlyNestedCanalizing_of_coordOnly {n : ℕ} {β : Type*}
    (i₀ : Fin n) (g : ℤ → β) :
    ∀ (m : ℕ) (Ω : Fin n → Finset ℤ) (f : Domain Ω → β),
      (∀ i, (Ω i).Nonempty) → (Ω i₀).card = m →
      (∀ x : Domain Ω, f x = g (x i₀).1) →
      IsSoftlyNestedCanalizing Ω f
  | 0, Ω, f, hΩ, hm, _ => by
      have hpos := (hΩ i₀).card_pos; omega
  | 1, Ω, f, hΩ, hm, hval => by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hm
      have hconst : f = fun _ ↦ g u := funext fun x ↦ by
        have hx : (x i₀).1 = u := Finset.mem_singleton.mp (hu ▸ (x i₀).2)
        rw [hval x, hx]
      rw [hconst]
      exact isSoftlyNestedCanalizing_const Ω hΩ (g u)
  | m + 2, Ω, f, hΩ, hm, hval => by
      have h2 : 2 ≤ (Ω i₀).card := by omega
      have hgt : 1 < Fintype.card (Domain Ω) := (one_lt_card_domain_iff Ω hΩ).mpr ⟨i₀, h2⟩
      let a := (Ω i₀).min' (hΩ i₀)
      have ha : a ∈ Ω i₀ := Finset.min'_mem _ (hΩ i₀)
      refine .step Ω f hΩ hgt i₀ h2 a ha (Or.inl rfl) (g a) (fun x hx ↦ by rw [hval x, hx]) ?_
      refine isSoftlyNestedCanalizing_of_coordOnly i₀ g (m + 1) (restrictDomain Ω i₀ a)
        (restrictFun Ω i₀ a f) (restrictDomain_nonempty hΩ h2 a) ?_
        (fun x ↦ hval (restrictIncl Ω i₀ a x))
      rw [restrictDomain_same, Finset.card_erase_of_mem ha, hm]; simp

private lemma peel_step_conj_box {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (J : Finset (Fin n))
    (A : (i : Fin n) → Finset (Fin (k i)))
    (hf : HasStructureS f i₀ B₁ B₂ (fun x ↦ ∀ j ∈ J, x j ∈ A j))
    (Ω : Fin n → Finset ℤ) (hsub : ∀ i, Ω i ⊆ intRange (k i))
    (hbox : ∀ i, IsBoxInterval (Ω i))
    (hAsub : ∀ j ∈ J, (A j).image (fun y : Fin (k j) ↦ (y : ℤ)) ⊆ Ω j)
    {j : Fin n} (hjJ : j ∈ J) (hAj_ne : (A j).Nonempty) (a : ℤ) (ha_mem : a ∈ Ω j)
    (hext : a = (Ω j).min' (hbox j).1 ∨ a = (Ω j).max' (hbox j).1)
    (ha_notA : a ∉ (A j).image (fun y : Fin (k j) ↦ (y : ℤ)))
    (hN_pos : 0 < (Ω j \ (A j).image (fun y : Fin (k j) ↦ (y : ℤ))).card)
    (hih : ∀ Ω' : Fin n → Finset ℤ, ∀ hsub' : ∀ i, Ω' i ⊆ intRange (k i),
      (∀ i, IsBoxInterval (Ω' i)) →
      (∀ i ∈ J, (A i).image (fun y : Fin (k i) ↦ (y : ℤ)) ⊆ Ω' i) →
      (∑ i ∈ J, (Ω' i \ (A i).image (fun y : Fin (k i) ↦ (y : ℤ))).card) <
        (∑ i ∈ J, (Ω i \ (A i).image (fun y : Fin (k i) ↦ (y : ℤ))).card) →
      IsSoftlyNestedCanalizing Ω' (subsetFun hsub' (liftFun f))) :
    IsSoftlyNestedCanalizing Ω (subsetFun hsub (liftFun f)) := by
  let AInt : (i : Fin n) → Finset ℤ := fun i ↦ (A i).image (fun y : Fin (k i) ↦ (y : ℤ))
  have hne : ∀ i, (Ω i).Nonempty := fun i ↦ (hbox i).1
  have ha_ne_elem : ∃ u ∈ AInt j, u ≠ a := by
    obtain ⟨y, hy⟩ := hAj_ne
    exact ⟨(y : ℤ), Finset.mem_image_of_mem _ hy,
      fun heq ↦ ha_notA (heq ▸ Finset.mem_image_of_mem _ hy)⟩
  obtain ⟨u, huA, hua⟩ := ha_ne_elem
  have h2 : 2 ≤ (Ω j).card := Finset.one_lt_card.mpr ⟨a, ha_mem, u, hAsub j hjJ huA, hua.symm⟩
  have hgt : 1 < Fintype.card (Domain Ω) := (one_lt_card_domain_iff Ω hne).mpr ⟨j, h2⟩
  refine .step Ω (subsetFun hsub (liftFun f)) hne hgt j h2 a ha_mem hext 0 (fun x hx ↦ ?_) ?_
  · simp only [subsetFun_apply, liftFun_apply]
    refine (hf.eval_zero_iff _).mpr (Or.inr fun hφ ↦ ha_notA ?_)
    exact Finset.mem_image.mpr
      ⟨_, hφ j hjJ, (coe_finEquivIntRange_symm (subsetIncl hsub x j)).trans hx⟩
  · let Ω' := restrictDomain Ω j a
    have hsub' : ∀ i, Ω' i ⊆ intRange (k i) := fun i ↦
      Finset.Subset.trans (restrictDomain_subset Ω j a i) (hsub i)
    have hbox' : ∀ i, IsBoxInterval (Ω' i) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa [Ω', restrictDomain_same] using isBoxInterval_erase_ext (hbox i) h2 hext
      · simpa [Ω', restrictDomain_of_ne _ hij] using hbox i
    have hAsub' : ∀ i ∈ J, AInt i ⊆ Ω' i := fun i hi ↦ by
      by_cases hij : i = j
      · subst hij; dsimp only [Ω']; rw [restrictDomain_same]
        exact Finset.subset_erase.mpr ⟨hAsub i hi, ha_notA⟩
      · dsimp only [Ω']; rw [restrictDomain_of_ne _ hij]; exact hAsub i hi
    have hlt : ∑ i ∈ J, (Ω' i \ AInt i).card < ∑ i ∈ J, (Ω i \ AInt i).card := by
      have h1 := Finset.add_sum_erase J (fun i ↦ (Ω i \ AInt i).card) hjJ
      have h2 := Finset.add_sum_erase J (fun i ↦ (Ω' i \ AInt i).card) hjJ
      have hrest : ∑ i ∈ J.erase j, (Ω' i \ AInt i).card = ∑ i ∈ J.erase j, (Ω i \ AInt i).card :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [Ω']; rw [restrictDomain_of_ne _ (Finset.mem_erase.mp hi).1]
      have hsdiff : Ω' j \ AInt j = (Ω j \ AInt j).erase a := by
        ext z; simp only [Ω', restrictDomain_same, Finset.mem_sdiff, Finset.mem_erase]; tauto
      have ha_sdiff : a ∈ Ω j \ AInt j := Finset.mem_sdiff.mpr ⟨ha_mem, ha_notA⟩
      have hcard : (Ω' j \ AInt j).card < (Ω j \ AInt j).card := by
        have hposj : 0 < (Ω j \ AInt j).card := hN_pos
        rw [hsdiff, Finset.card_erase_of_mem ha_sdiff]; omega
      linarith
    exact (hih Ω' hsub' hbox' hAsub' hlt).of_fun_eq fun _ ↦ rfl

private lemma isSoftlyNestedCanalizing_conj_box {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (J : Finset (Fin n))
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ∈ J, IsSegment (A i))
    (hf : HasStructureS f i₀ B₁ B₂ (fun x ↦ ∀ j ∈ J, x j ∈ A j)) :
    ∀ (N : ℕ) (Ω : Fin n → Finset ℤ) (hsub : ∀ i, Ω i ⊆ intRange (k i)),
      (∀ i, IsBoxInterval (Ω i)) →
      (∀ j ∈ J, ((A j).image (fun y : Fin (k j) ↦ (y : ℤ))) ⊆ Ω j) →
      (∑ j ∈ J, (Ω j \ ((A j).image (fun y : Fin (k j) ↦ (y : ℤ)))).card) = N →
      IsSoftlyNestedCanalizing Ω (subsetFun hsub (liftFun f)) := by
  let AInt : (j : Fin n) → Finset ℤ := fun j ↦ (A j).image (fun y : Fin (k j) ↦ (y : ℤ))
  have hmemA : ∀ (j : Fin n) (x : Domain (fun i ↦ intRange (k i))),
      (x j).1 ∈ AInt j ↔ finEquivIntRange.symm (x j) ∈ A j := fun j x ↦ by
    simp only [AInt, Finset.mem_image]
    refine ⟨?_, fun hx ↦ ⟨_, hx, coe_finEquivIntRange_symm (x j)⟩⟩
    rintro ⟨y, hy, hyx⟩
    exact (Fin.ext (Int.ofNat.inj (hyx.trans (coe_finEquivIntRange_symm (x j)).symm)) :
      y = finEquivIntRange.symm (x j)) ▸ hy
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Ω hsub hbox hAsub hN
    have hne : ∀ i, (Ω i).Nonempty := fun i ↦ (hbox i).1
    by_cases h0 : N = 0
    · have hΩ_eq : ∀ j ∈ J, Ω j = AInt j := fun j hj ↦ by
        have hle : (Ω j \ AInt j).card ≤ N := hN ▸
          Finset.single_le_sum (f := fun i ↦ (Ω i \ AInt i).card) (fun _ _ ↦ Nat.zero_le _) hj
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp (by omega))) (hAsub j hj)
      let B₁Int : Finset ℤ := B₁.image (fun y : Fin (k i₀) ↦ (y : ℤ))
      let B₂Int : Finset ℤ := B₂.image (fun y : Fin (k i₀) ↦ (y : ℤ))
      have hmemB : ∀ (B : Finset (Fin (k i₀))) (x : Domain (fun i ↦ intRange (k i))),
          (x i₀).1 ∈ B.image (fun y : Fin (k i₀) ↦ (y : ℤ)) ↔
            finEquivIntRange.symm (x i₀) ∈ B := fun B x ↦ by
        simp only [Finset.mem_image]
        refine ⟨?_, fun hx ↦ ⟨_, hx, coe_finEquivIntRange_symm (x i₀)⟩⟩
        rintro ⟨y, hy, hyx⟩
        exact (Fin.ext (Int.ofNat.inj (hyx.trans (coe_finEquivIntRange_symm (x i₀)).symm)) :
          y = finEquivIntRange.symm (x i₀)) ▸ hy
      let g : ℤ → Fin 3 := fun z ↦
        if z ∈ B₁Int then 1 else if z ∈ B₂Int then 2 else 0
      refine isSoftlyNestedCanalizing_of_coordOnly i₀ g (Ω i₀).card Ω
        (subsetFun hsub (liftFun f)) hne rfl fun x ↦ ?_
      have hφ : ∀ j ∈ J, finEquivIntRange.symm (subsetIncl hsub x j) ∈ A j := fun j hj ↦ by
        rw [← hmemA j (subsetIncl hsub x)]; simp only [subsetIncl_apply_coe]
        rw [← hΩ_eq j hj]; exact (x j).2
      have hmb1 : (x i₀).1 ∈ B₁Int ↔ finEquivIntRange.symm (subsetIncl hsub x i₀) ∈ B₁ := by
        simpa [B₁Int] using hmemB B₁ (subsetIncl hsub x)
      have hmb2 : (x i₀).1 ∈ B₂Int ↔ finEquivIntRange.symm (subsetIncl hsub x i₀) ∈ B₂ := by
        simpa [B₂Int] using hmemB B₂ (subsetIncl hsub x)
      simp only [subsetFun_apply, liftFun_apply, g]
      split_ifs with hb1 hb2
      · exact (hf.2.2 _).1.mpr ⟨hmb1.mp hb1, hφ⟩
      · exact (hf.2.2 _).2.mpr ⟨hmb2.mp hb2, hφ⟩
      · exact (hf.eval_zero_iff _).mpr (Or.inl ⟨mt hmb1.mpr hb1, mt hmb2.mpr hb2⟩)
    · have hposN : 0 < ∑ j ∈ J, (Ω j \ AInt j).card := by rw [hN]; omega
      obtain ⟨j, hjJ, hjpos⟩ := Finset.sum_pos_iff.mp hposN
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hjpos
      have hw' := Finset.mem_sdiff.mp hw
      have hwk : 0 ≤ w ∧ w < k j := mem_intRange_iff.mp (hsub j hw'.1)
      have hAj_seg := (isSegment_iff (A j)).mp (hA j hjJ)
      have hstep : ∀ (a : ℤ) (ha : a ∈ Ω j)
          (hext : a = (Ω j).min' (hbox j).1 ∨ a = (Ω j).max' (hbox j).1) (hna : a ∉ AInt j),
          IsSoftlyNestedCanalizing Ω (subsetFun hsub (liftFun f)) := fun a ha hext hna ↦
        peel_step_conj_box i₀ B₁ B₂ J A hf Ω hsub hbox hAsub hjJ hAj_seg.1 a ha hext hna hjpos
          fun Ω' hsub' hbox' hAsub' hlt ↦ ih _ (hN ▸ hlt) Ω' hsub' hbox' hAsub' rfl
      rcases hAj_seg.2.2 with ⟨u, hu⟩ | ⟨l, hl⟩
      · refine hstep _ (Finset.max'_mem _ (hne j)) (Or.inr rfl) fun haA ↦ ?_
        have hw_gt : (u.1 : ℤ) < w := by
          by_contra hle
          apply hw'.2
          refine Finset.mem_image.mpr ⟨⟨w.toNat, by omega⟩, ?_, by simp; omega⟩
          rw [hu, Finset.mem_Iic, Fin.le_def]; dsimp; omega
        rcases Finset.mem_image.mp haA with ⟨y, hy, hya⟩
        rw [hu, Finset.mem_Iic, Fin.le_def] at hy
        have hwa : w ≤ (Ω j).max' (hne j) := Finset.le_max' _ _ hw'.1
        omega
      · refine hstep _ (Finset.min'_mem _ (hne j)) (Or.inl rfl) fun haA ↦ ?_
        have hw_lt : w < (l.1 : ℤ) := by
          by_contra hge
          apply hw'.2
          refine Finset.mem_image.mpr ⟨⟨w.toNat, by omega⟩, ?_, by simp; omega⟩
          rw [hl, Finset.mem_Ici, Fin.le_def]; dsimp; omega
        rcases Finset.mem_image.mp haA with ⟨y, hy, hya⟩
        rw [hl, Finset.mem_Ici, Fin.le_def] at hy
        have haw : (Ω j).min' (hne j) ≤ w := Finset.min'_le _ _ hw'.1
        omega

/-- Any rule of structure `(S)` whose context `φ` is a conjunction of segment conditions over
`J` (`i₀ ∉ J`) is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem structureS_conj_isSoftlyNestedCanalizing {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (J : Finset (Fin n))
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ∈ J, IsSegment (A i))
    (hf : HasStructureS f i₀ B₁ B₂ (fun x ↦ ∀ j ∈ J, x j ∈ A j)) :
    IsSoftlyNestedCanalizingFun f := by
  rw [isSoftlyNestedCanalizingFun_def]
  have hsub : ∀ i, intRange (k i) ⊆ intRange (k i) := fun _ ↦ Finset.Subset.rfl
  have hbox : ∀ i, IsBoxInterval (intRange (k i)) := fun i ↦ isBoxInterval_intRange (hk i)
  have hAsub : ∀ j ∈ J, (A j).image (fun y : Fin (k j) ↦ (y : ℤ)) ⊆ intRange (k j) := by
    intro j _ z hz
    rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
    exact mem_intRange_iff.mpr ⟨Int.natCast_nonneg y, Int.ofNat_lt.mpr y.isLt⟩
  exact (isSoftlyNestedCanalizing_conj_box i₀ B₁ B₂ J A hA hf _ _ hsub hbox hAsub rfl
    ).of_fun_eq fun _ ↦ rfl

/-- **Situation (b)** of Section 4.2: if `f` has structure `(S)` at `i₀`
with three distinct output regions (`B₁.Nonempty`, `B₂.Nonempty`, and some `u ∉ B₁ ∪ B₂`) and
conjunctive segment context `∀ j ∈ J, x j ∈ A j` (`i₀ ∉ J`), then `f` is SNC, not multivalued NC,
WNC, and both Van Ham Booleanization threshold components are partial NC. -/
theorem structureS_conj_multivalued_snc_not_nc {n : ℕ} {k : Fin n → ℕ}
    (hn : 0 < n) (hk : ∀ i, 0 < k i)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hB₀ : ∃ u : Fin (k i₀), u ∉ B₁ ∧ u ∉ B₂)
    (J : Finset (Fin n)) (hi₀J : i₀ ∉ J)
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ∈ J, IsSegment (A i))
    (hf : HasStructureS f i₀ B₁ B₂ (fun x ↦ ∀ j ∈ J, x j ∈ A j)) :
    IsSoftlyNestedCanalizingFun f ∧
      ¬ IsMixedNC hn f ∧
      IsWeaklyNestedCanalizingFun f ∧
      (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
        (booleanizeFun hk f a)) := by
  have hsnc := structureS_conj_isSoftlyNestedCanalizing hk i₀ B₁ B₂ J A hA hf
  refine ⟨hsnc, ?_, hsnc.isWeaklyNestedCanalizingFun,
    isPartialNestedCanalizing_booleanizeFun_of_snc hk hsnc⟩
  classical
  intro hnc
  obtain ⟨b₁, hb₁⟩ := hB₁
  obtain ⟨b₂, hb₂⟩ := hB₂
  obtain ⟨b₀, hb₀1, hb₀2⟩ := hB₀
  let base : (i : Fin n) → Fin (k i) := fun i ↦
    if hi : i ∈ J then (hA i hi).1.choose else ⟨0, hk i⟩
  have hbase_φ : ∀ j ∈ J, base j ∈ A j := fun j hj ↦ by
    simp only [base, hj, ↓reduceDIte]; exact (hA j hj).1.choose_spec
  have hup_φ : ∀ u : Fin (k i₀), ∀ j ∈ J, Function.update base i₀ u j ∈ A j := fun u j hj ↦ by
    rw [Function.update_of_ne (fun (h : j = i₀) ↦ hi₀J (h ▸ hj))]
    exact hbase_φ j hj
  have hf0 : f (Function.update base i₀ b₀) = 0 :=
    (hf.eval_zero_iff _).mpr (Or.inl ⟨by simpa using hb₀1, by simpa using hb₀2⟩)
  have hf1 : f (Function.update base i₀ b₁) = 1 :=
    (hf.2.2 _).1.mpr ⟨by simpa using hb₁, hup_φ b₁⟩
  have hf2 : f (Function.update base i₀ b₂) = 2 :=
    (hf.2.2 _).2.mpr ⟨by simpa using hb₂, hup_φ b₂⟩
  let img := Finset.univ.image (fun u : Fin (k i₀) ↦ f (Function.update base i₀ u))
  have hsub : {(0 : Fin 3), 1, 2} ⊆ img := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨b₀, Finset.mem_univ _, hf0⟩
    · exact Finset.mem_image.mpr ⟨b₁, Finset.mem_univ _, hf1⟩
    · exact Finset.mem_image.mpr ⟨b₂, Finset.mem_univ _, hf2⟩
  have hle := (Finset.card_le_card hsub).trans (hnc.card_image_fiber_le_two base i₀)
  have h3 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card = 3 := by decide
  omega

end SituationB

/-! ### Situation (c): Disjunctive Segment Context -/

section SituationC

private lemma exists_notMem_of_ne_univ {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ Finset.univ) :
    ∃ y : Fin m, y ∉ S := by
  by_contra hall; push Not at hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)

private lemma pair_subset_intRangeS {m : ℕ} (u v : Fin m) :
    ({(u.1 : ℤ), (v.1 : ℤ)} : Finset ℤ) ⊆ intRange m := fun _ hz ↦ by
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact mem_intRange_iff.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_singleton.mp h]; exact mem_intRange_iff.mpr ⟨by omega, by omega⟩

private lemma not_isWeaklyNestedCanalizing_of_orSwitchS {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (a₀ a₁ : Fin (k i₀)) (ha : a₀ ≠ a₁) (b₀ b₁ : Fin (k i₁)) (c₀ c₁ : Fin (k i₂))
    (base : (i : Fin n) → Fin (k i))
    (h000_010 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₁) i₂ c₀))
    (h000_001 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₁))
    (h100_110 : f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₁) i₂ c₀))
    (h010_110 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₁) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₁) i₂ c₀))
    (h001_101 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₁) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₀) i₂ c₁)) :
    ¬ IsWeaklyNestedCanalizingFun f := by
  classical
  rw [isWeaklyNestedCanalizingFun_def]; intro hwnc
  let pt : Fin (k i₀) → Fin (k i₁) → Fin (k i₂) → (i : Fin n) → Fin (k i) := fun x y z ↦
    Function.update (Function.update (Function.update base i₀ x) i₁ y) i₂ z
  let Ω' : Fin n → Finset ℤ := fun i ↦
    if i = i₀ then {(a₀.1 : ℤ), (a₁.1 : ℤ)} else if i = i₁ then {(b₀.1 : ℤ), (b₁.1 : ℤ)}
    else if i = i₂ then {(c₀.1 : ℤ), (c₁.1 : ℤ)} else {((base i).1 : ℤ)}
  have hsub : ∀ i : Fin n, Ω' i ⊆ intRange (k i) := fun i ↦ by
    dsimp only [Ω']; split_ifs with hi0 hi1 hi2
    · exact hi0 ▸ pair_subset_intRangeS a₀ a₁
    · exact hi1 ▸ pair_subset_intRangeS b₀ b₁
    · exact hi2 ▸ pair_subset_intRangeS c₀ c₁
    · exact Finset.singleton_subset_iff.mpr (mem_intRange_iff.mpr ⟨by omega, by omega⟩)
  have hne : ∀ i : Fin n, (Ω' i).Nonempty := fun i ↦ by dsimp only [Ω']; split_ifs <;> simp
  have hcard : 1 < Fintype.card (Domain Ω') := by
    refine (one_lt_card_domain_iff Ω' hne).mpr ⟨i₀, ?_⟩
    have h0 : Ω' i₀ = {(a₀.1 : ℤ), (a₁.1 : ℤ)} := by simp [Ω']
    rw [h0, Finset.card_insert_of_notMem]; · simp
    · simp only [Finset.mem_singleton]; intro h; apply ha; ext; omega
  cases hwnc.restrict_subset hsub hne with
  | base _ _ _ hc => omega
  | step _ _ _ _ i hi v hv val hcan _ =>
      let liftPt (x : Fin (k i₀)) (y : Fin (k i₁)) (z : Fin (k i₂))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁) (hz : (z.1 : ℤ) ∈ Ω' i₂) :
          Domain Ω' := fun j ↦
        if hj0 : j = i₀ then ⟨(x.1 : ℤ), hj0 ▸ hx⟩
        else if hj1 : j = i₁ then ⟨(y.1 : ℤ), hj1 ▸ hy⟩
        else if hj2 : j = i₂ then ⟨(z.1 : ℤ), hj2 ▸ hz⟩
        else ⟨((base j).1 : ℤ), by dsimp only [Ω']; simp [hj0, hj1, hj2]⟩
      have heval : ∀ (x : Fin (k i₀)) (y : Fin (k i₁)) (z : Fin (k i₂))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁) (hz : (z.1 : ℤ) ∈ Ω' i₂),
          subsetFun hsub (liftFun f) (liftPt x y z hx hy hz) = f (pt x y z) :=
        fun x y z hx hy hz ↦ by
          simp only [subsetFun_apply, liftFun_apply]; congr 1; funext j; apply Fin.ext
          apply Nat.cast_injective (R := ℤ); rw [coe_finEquivIntRange_symm, subsetIncl_apply_coe]
          dsimp only [liftPt, pt]
          by_cases hj0 : j = i₀; · subst hj0; simp [h01, h02]
          by_cases hj1 : j = i₁; · subst hj1; simp [hj0, h12]
          by_cases hj2 : j = i₂; · subst hj2; simp [hj0, hj1]
          simp [hj0, hj1, hj2]
      have hpair : ∀ {x x' : Fin (k i₀)} {y y' : Fin (k i₁)} {z z' : Fin (k i₂)}
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hx' : (x'.1 : ℤ) ∈ Ω' i₀)
          (hy : (y.1 : ℤ) ∈ Ω' i₁) (hy' : (y'.1 : ℤ) ∈ Ω' i₁)
          (hz : (z.1 : ℤ) ∈ Ω' i₂) (hz' : (z'.1 : ℤ) ∈ Ω' i₂),
          (liftPt x y z hx hy hz i).1 = v → (liftPt x' y' z' hx' hy' hz' i).1 = v →
          f (pt x y z) = f (pt x' y' z') := fun hx hx' hy hy' hz hz' h1 h2 ↦
        (heval _ _ _ hx hy hz).symm.trans
          ((hcan _ h1).trans ((hcan _ h2).symm.trans (heval _ _ _ hx' hy' hz')))
      have ha0 : (a₀.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have ha1 : (a₁.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have hb0 : (b₀.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      have hb1 : (b₁.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      have hc0 : (c₀.1 : ℤ) ∈ Ω' i₂ := by simp [Ω', h02.symm, h12.symm]
      have hc1 : (c₁.1 : ℤ) ∈ Ω' i₂ := by simp [Ω', h02.symm, h12.symm]
      by_cases hi0 : i = i₀
      · subst hi0; simp only [Ω', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact h000_010 (hpair ha0 ha0 hb0 hb1 hc0 hc0 (by simp [liftPt]) (by simp [liftPt]))
        · exact h100_110 (hpair ha1 ha1 hb0 hb1 hc0 hc0 (by simp [liftPt]) (by simp [liftPt]))
      · by_cases hi1 : i = i₁
        · subst hi1; simp only [Ω', hi0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact h000_001
              (hpair ha0 ha0 hb0 hb0 hc0 hc1 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
          · exact h010_110
              (hpair ha0 ha1 hb1 hb1 hc0 hc0 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
        · by_cases hi2 : i = i₂
          · subst hi2
            simp only [Ω', hi0, hi1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact h000_010 (hpair ha0 ha0 hb0 hb1 hc0 hc0
                (by simp [liftPt, hi0, hi1]) (by simp [liftPt, hi0, hi1]))
            · exact h001_101 (hpair ha0 ha1 hb0 hb0 hc1 hc1
                (by simp [liftPt, hi0, hi1]) (by simp [liftPt, hi0, hi1]))
          · have hcard1 : Ω' i = {((base i).1 : ℤ)} := by simp [Ω', hi0, hi1, hi2]
            rw [hcard1, Finset.card_singleton] at hi; omega

/-- **Situation (c)** non-WNC criterion: if `f` has structure `(S)` at `i₀`
with `B₁.Nonempty`, `B₂.Nonempty`, and a conjunction-disjunction context `φ` whose disjunctive
indices `J_disj` contain at least two distinct segment variables `j₁ ≠ j₂`, then `f` is not weakly
nested canalizing (hence neither SNC nor NC). -/
theorem structureS_disj_not_wnc {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (J_conj J_disj : Finset (Fin n)) (hi₀c : i₀ ∉ J_conj) (hi₀d : i₀ ∉ J_disj)
    (hdisj : Disjoint J_conj J_disj)
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ∈ J_conj, (A i).Nonempty)
    (D : (j : Fin n) → Finset (Fin (k j))) (hD : ∀ j ∈ J_disj, (D j).Nonempty ∧ D j ≠ Finset.univ)
    (j₁ j₂ : Fin n) (hj₁ : j₁ ∈ J_disj) (hj₂ : j₂ ∈ J_disj) (hj₁₂ : j₁ ≠ j₂)
    (hf : HasStructureS f i₀ B₁ B₂
      (fun x ↦ (∀ i ∈ J_conj, x i ∈ A i) ∧ (∃ j ∈ J_disj, x j ∈ D j))) :
    ¬ IsWeaklyNestedCanalizingFun f := by
  classical
  obtain ⟨a₀, ha₀⟩ := hB₁
  obtain ⟨a₁, ha₁⟩ := hB₂
  have ha_ne : a₀ ≠ a₁ := fun h ↦ Finset.disjoint_left.mp hf.1 ha₀ (h ▸ ha₁)
  obtain ⟨d₁, hd₁⟩ := (hD j₁ hj₁).1
  obtain ⟨e₁, he₁⟩ := exists_notMem_of_ne_univ (hD j₁ hj₁).2
  obtain ⟨d₂, hd₂⟩ := (hD j₂ hj₂).1
  obtain ⟨e₂, he₂⟩ := exists_notMem_of_ne_univ (hD j₂ hj₂).2
  have hi₀1 : i₀ ≠ j₁ := fun h ↦ hi₀d (h ▸ hj₁)
  have hi₀2 : i₀ ≠ j₂ := fun h ↦ hi₀d (h ▸ hj₂)
  let base : (i : Fin n) → Fin (k i) := fun i ↦
    if hi : i ∈ J_conj then (hA i hi).choose
    else if hd : i ∈ J_disj then (exists_notMem_of_ne_univ (hD i hd).2).choose
    else ⟨0, hk i⟩
  have hbase_conj : ∀ i ∈ J_conj, base i ∈ A i := fun i hi ↦ by
    simp only [base, hi, ↓reduceDIte]; exact (hA i hi).choose_spec
  have hbase_disj : ∀ j ∈ J_disj, base j ∉ D j := fun j hj ↦ by
    have hjc : j ∉ J_conj := Finset.disjoint_right.mp hdisj hj
    simp only [base, hjc, hj, ↓reduceDIte]
    exact (exists_notMem_of_ne_univ (hD j hj).2).choose_spec
  let pt := fun (u : Fin (k i₀)) (v : Fin (k j₁)) (w : Fin (k j₂)) ↦
    Function.update (Function.update (Function.update base i₀ u) j₁ v) j₂ w
  have hconj_pt : ∀ u v w, ∀ i ∈ J_conj, pt u v w i ∈ A i := fun u v w i hi ↦ by
    have hi0 : i ≠ i₀ := fun h ↦ hi₀c (h ▸ hi)
    have hi1 : i ≠ j₁ := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj₁)
    have hi2 : i ≠ j₂ := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj₂)
    simpa [pt, hi0, hi1, hi2] using hbase_conj i hi
  have hpt00 : ∀ u, ¬ (∃ j ∈ J_disj, pt u e₁ e₂ j ∈ D j) := fun u ⟨j, hj, hjD⟩ ↦ by
    by_cases hjj2 : j = j₂
    · subst hjj2; simp only [pt, Function.update_self] at hjD; exact he₂ hjD
    · by_cases hjj1 : j = j₁
      · subst hjj1; simp only [pt, Function.update_of_ne hjj2, Function.update_self] at hjD
        exact he₁ hjD
      · have hji0 : j ≠ i₀ := fun h ↦ hi₀d (h ▸ hj)
        simp only [pt, Function.update_of_ne hjj2, Function.update_of_ne hjj1,
          Function.update_of_ne hji0] at hjD
        exact hbase_disj j hj hjD
  have h000 : f (pt a₀ e₁ e₂) = 0 := (hf.eval_zero_iff _).mpr (Or.inr fun h ↦ hpt00 a₀ h.2)
  have h100 : f (pt a₁ e₁ e₂) = 0 := (hf.eval_zero_iff _).mpr (Or.inr fun h ↦ hpt00 a₁ h.2)
  have hpt10_disj : ∀ u, ∃ j ∈ J_disj, pt u d₁ e₂ j ∈ D j := fun u ↦
    ⟨j₁, hj₁, by simpa [pt, hj₁₂] using hd₁⟩
  have hpt01_disj : ∀ u, ∃ j ∈ J_disj, pt u e₁ d₂ j ∈ D j := fun u ↦
    ⟨j₂, hj₂, by simpa [pt] using hd₂⟩
  have h010 : f (pt a₀ d₁ e₂) = 1 := (hf.2.2 _).1.mpr
    ⟨by simpa [pt, hi₀1, hi₀2] using ha₀, ⟨hconj_pt a₀ d₁ e₂, hpt10_disj a₀⟩⟩
  have h001 : f (pt a₀ e₁ d₂) = 1 := (hf.2.2 _).1.mpr
    ⟨by simpa [pt, hi₀1, hi₀2] using ha₀, ⟨hconj_pt a₀ e₁ d₂, hpt01_disj a₀⟩⟩
  have h110 : f (pt a₁ d₁ e₂) = 2 := (hf.2.2 _).2.mpr
    ⟨by simpa [pt, hi₀1, hi₀2] using ha₁, ⟨hconj_pt a₁ d₁ e₂, hpt10_disj a₁⟩⟩
  have h101 : f (pt a₁ e₁ d₂) = 2 := (hf.2.2 _).2.mpr
    ⟨by simpa [pt, hi₀1, hi₀2] using ha₁, ⟨hconj_pt a₁ e₁ d₂, hpt01_disj a₁⟩⟩
  refine not_isWeaklyNestedCanalizing_of_orSwitchS i₀ j₁ j₂ hi₀1 hi₀2 hj₁₂
    a₀ a₁ ha_ne e₁ d₁ e₂ d₂ base ?_ ?_ ?_ ?_ ?_
  · rw [show f _ = 0 from h000, show f _ = 1 from h010]; decide
  · rw [show f _ = 0 from h000, show f _ = 1 from h001]; decide
  · rw [show f _ = 0 from h100, show f _ = 2 from h110]; decide
  · rw [show f _ = 1 from h010, show f _ = 2 from h110]; decide
  · rw [show f _ = 1 from h001, show f _ = 2 from h101]; decide

private def dropCoord {ι : Type*} [DecidableEq ι] (i : ι) (L : List (ι × Bool)) :
    List ({j : ι // j ≠ i} × Bool) :=
  L.filterMap fun p ↦ if h : p.1 = i then none else some (⟨p.1, h⟩, p.2)

private lemma mem_dropCoord_iff {ι : Type*} [DecidableEq ι] (i : ι) (L : List (ι × Bool))
    (q : {j : ι // j ≠ i} × Bool) :
    q ∈ dropCoord i L ↔ (q.1.1, q.2) ∈ L := by
  rcases q with ⟨⟨q1, hq1⟩, q2⟩
  rw [dropCoord, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hsome⟩
    by_cases h : a = i
    · simp [h] at hsome
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hsome
      have ha : a = q1 := congrArg (fun p ↦ p.1.1) hsome
      have hb : b = q2 := congrArg Prod.snd hsome
      change (q1, q2) ∈ L
      rw [← ha, ← hb]; exact hab
  · intro hmem
    refine ⟨(q1, q2), hmem, ?_⟩
    simp [hq1]

private lemma length_dropCoord {ι : Type*} [DecidableEq ι] (i : ι) :
    ∀ (L : List (ι × Bool)), i ∉ L.map Prod.fst → (dropCoord i L).length = L.length
  | [], _ => rfl
  | ⟨a, b⟩ :: L, hni => by
      simp only [List.map_cons, List.mem_cons, not_or] at hni
      have ha : a ≠ i := Ne.symm hni.1
      have hhead : dropCoord i (⟨a, b⟩ :: L) = (⟨a, ha⟩, b) :: dropCoord i L := by
        simp [dropCoord, ha]
      rw [hhead, List.length_cons, List.length_cons, length_dropCoord i L hni.2]

private lemma nodup_dropCoord {ι : Type*} [DecidableEq ι] (i : ι) :
    ∀ (L : List (ι × Bool)), (L.map Prod.fst).Nodup → ((dropCoord i L).map Prod.fst).Nodup
  | [], _ => by simp [dropCoord]
  | ⟨a, b⟩ :: L, hnodup => by
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hih := nodup_dropCoord i L hnodup.2
      by_cases ha : a = i
      · rw [show dropCoord i (⟨a, b⟩ :: L) = dropCoord i L by simp [dropCoord, ha]]
        exact hih
      · have hhead : (dropCoord i (⟨a, b⟩ :: L)).map Prod.fst =
            ⟨a, ha⟩ :: (dropCoord i L).map Prod.fst := by
          simp [dropCoord, ha]
        rw [hhead, List.nodup_cons]
        refine ⟨fun hmem ↦ hnodup.1 ?_, hih⟩
        rcases List.mem_map.mp hmem with ⟨q, hq, hqa⟩
        have hq' := (mem_dropCoord_iff i L q).mp hq
        rw [show a = q.1.1 from congrArg Subtype.val hqa.symm]
        exact List.mem_map.mpr ⟨_, hq', rfl⟩

private lemma disjoint_dropCoord {ι : Type*} [DecidableEq ι] (i : ι) {L₁ L₂ : List (ι × Bool)}
    (hdisj : List.Disjoint (L₁.map Prod.fst) (L₂.map Prod.fst)) :
    List.Disjoint ((dropCoord i L₁).map Prod.fst) ((dropCoord i L₂).map Prod.fst) := by
  intro q hq1 hq2
  rcases List.mem_map.mp hq1 with ⟨p₁, hp1, rfl⟩
  rcases List.mem_map.mp hq2 with ⟨p₂, hp2, hp12⟩
  have h1 : p₁.1.1 ∈ L₁.map Prod.fst :=
    List.mem_map.mpr ⟨_, (mem_dropCoord_iff i L₁ p₁).mp hp1, rfl⟩
  have h2 : p₁.1.1 ∈ L₂.map Prod.fst := List.mem_map.mpr
    ⟨_, (mem_dropCoord_iff i L₂ p₂).mp hp2, congrArg Subtype.val hp12⟩
  exact hdisj h1 h2

private lemma exists_dropCoord_pinEmbed {ι : Type*} [DecidableEq ι] (i : ι) (c : Bool)
    (y : {j : ι // j ≠ i} → Bool) (L : List (ι × Bool)) (hi : i ∉ L.map Prod.fst) :
    (∃ q ∈ dropCoord i L, y q.1 = q.2) ↔ (∃ p ∈ L, BooleanFunction.pinEmbed i c y p.1 = p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, hqy⟩
    refine ⟨(q.1.1, q.2), (mem_dropCoord_iff i L q).mp hq, ?_⟩
    simpa [BooleanFunction.pinEmbed_ne c y q.1.2] using hqy
  · rintro ⟨p, hp, hpy⟩
    have hpi : p.1 ≠ i := fun heq ↦ hi (List.mem_map.mpr ⟨p, hp, heq⟩)
    refine ⟨(⟨p.1, hpi⟩, p.2), (mem_dropCoord_iff i L _).mpr hp, ?_⟩
    simpa [BooleanFunction.pinEmbed_ne c y hpi] using hpy

private lemma forall_dropCoord_pinEmbed {ι : Type*} [DecidableEq ι] (i : ι) (c : Bool)
    (y : {j : ι // j ≠ i} → Bool) (L : List (ι × Bool)) (hi : i ∉ L.map Prod.fst) :
    (∀ q ∈ dropCoord i L, y q.1 = q.2) ↔ (∀ p ∈ L, BooleanFunction.pinEmbed i c y p.1 = p.2) := by
  refine ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩
  · have hpi : p.1 ≠ i := fun heq ↦ hi (List.mem_map.mpr ⟨p, hp, heq⟩)
    rw [BooleanFunction.pinEmbed_ne c y hpi]
    exact h (⟨p.1, hpi⟩, p.2) ((mem_dropCoord_iff i L _).mpr hp)
  · have hp := (mem_dropCoord_iff i L q).mp hq
    simpa [BooleanFunction.pinEmbed_ne c y q.1.2] using h (q.1.1, q.2) hp

private lemma isPartialNCPeel_disj :
    ∀ (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Set (ι → Bool)) (f : X → Bool)
      (disj : List (ι × Bool)),
      disj.length = m → (disj.map Prod.fst).Nodup →
      (∀ x : X, f x = true ↔ ∃ q ∈ disj, x.1 q.1 = q.2) →
      BooleanFunction.IsPartialNCPeel X f
  | 0, ι, _, _, X, f, disj, hlen, _, hspec => by
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      have hconst : f = fun _ ↦ false := funext fun x ↦ by
        rw [Bool.eq_false_iff]; intro ht; obtain ⟨_, hq, _⟩ := (hspec x).mp ht; simp at hq
      rw [hconst]
      exact (BooleanFunction.isPartialNestedCanalizing_iff_peel X (fun _ ↦ false)).mp
        ((BooleanFunction.isNestedCanalizing_const false).partial_of_subset X)
  | m + 1, ι, _, _, X, f, disj, hlen, hnodup, hspec => by
      cases disj with
      | nil => simp at hlen
      | cons hd disj' =>
        rcases hd with ⟨i, a⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.map_cons, List.nodup_cons] at hnodup
        refine .step f i a true (fun x hx ↦ (hspec x).mpr ⟨(i, a), by simp, hx⟩) ?_
        refine isPartialNCPeel_disj m (BooleanFunction.pinSet X i (!a))
          (fun y ↦ f ⟨BooleanFunction.pinEmbed i (!a) y, y.2⟩) (dropCoord i disj')
          ((length_dropCoord i disj' hnodup.1).trans hlen) (nodup_dropCoord i disj' hnodup.2)
          fun y ↦ ?_
        rw [hspec ⟨BooleanFunction.pinEmbed i (!a) y, y.2⟩]
        simp only [List.mem_cons, exists_eq_or_imp, BooleanFunction.pinEmbed_self]
        rw [← exists_dropCoord_pinEmbed i (!a) y disj' hnodup.1]
        exact ⟨fun h ↦ h.elim (fun heq ↦ absurd heq (Bool.not_ne_self a)) id, Or.inr⟩

private lemma isPartialNCPeel_conjDisj :
    ∀ (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Set (ι → Bool)) (f : X → Bool)
      (conj disj : List (ι × Bool)),
      conj.length = m → (conj.map Prod.fst).Nodup → (disj.map Prod.fst).Nodup →
      List.Disjoint (conj.map Prod.fst) (disj.map Prod.fst) →
      (∀ x : X, f x = true ↔ (∀ p ∈ conj, x.1 p.1 = p.2) ∧ (∃ q ∈ disj, x.1 q.1 = q.2)) →
      BooleanFunction.IsPartialNCPeel X f
  | 0, ι, _, _, X, f, conj, disj, hlen, _, hnd_d, _, hspec => by
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      refine isPartialNCPeel_disj disj.length X f disj rfl hnd_d fun x ↦ ?_
      simpa using hspec x
  | m + 1, ι, _, _, X, f, conj, disj, hlen, hnd_c, hnd_d, hdisj, hspec => by
      cases conj with
      | nil => simp at hlen
      | cons hd conj' =>
        rcases hd with ⟨i, a⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.map_cons, List.nodup_cons] at hnd_c
        have hi_d : i ∉ disj.map Prod.fst :=
          fun hmem ↦ hdisj (by simp : i ∈ i :: conj'.map Prod.fst) hmem
        have hc : BooleanFunction.IsCanalizingOnAt X f i (!a) false := fun x hx ↦ by
          rw [Bool.eq_false_iff]; intro ht
          have hia := ((hspec x).mp ht).1 (i, a) (by simp)
          dsimp only at hia; rw [hx] at hia; exact Bool.not_ne_self a hia
        refine .step f i (!a) false hc ?_
        have hdisj' : List.Disjoint (conj'.map Prod.fst) (disj.map Prod.fst) :=
          fun z hz1 hz2 ↦ hdisj (List.mem_cons_of_mem _ hz1) hz2
        refine isPartialNCPeel_conjDisj m (BooleanFunction.pinSet X i (!(!a)))
          (fun y ↦ f ⟨BooleanFunction.pinEmbed i (!(!a)) y, y.2⟩)
          (dropCoord i conj') (dropCoord i disj)
          ((length_dropCoord i conj' hnd_c.1).trans hlen) (nodup_dropCoord i conj' hnd_c.2)
          (nodup_dropCoord i disj hnd_d) (disjoint_dropCoord i hdisj') fun y ↦ ?_
        rw [hspec ⟨BooleanFunction.pinEmbed i (!(!a)) y, y.2⟩]
        simp only [List.mem_cons, forall_eq_or_imp, BooleanFunction.pinEmbed_self, Bool.not_not,
          true_and, forall_dropCoord_pinEmbed i (!(!a)) y conj' hnd_c.1,
          exists_dropCoord_pinEmbed i (!(!a)) y disj hi_d]

private lemma exists_vanHamList_of_segments {n : ℕ} {k : Fin n → ℕ}
    (J : Finset (Fin n)) (A : (i : Fin n) → Finset (Fin (k i)))
    (hA : ∀ i ∈ J, IsSegment (A i)) :
    ∃ L : List (VanHamIndex k × Bool),
      (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, p.1.1 ∈ J) ∧
      (∀ x : (i : Fin n) → Fin (k i),
        ((∀ i ∈ J, x i ∈ A i) ↔ (∀ p ∈ L, vanHamMap k x p.1 = p.2)) ∧
        ((∃ i ∈ J, x i ∈ A i) ↔ (∃ p ∈ L, vanHamMap k x p.1 = p.2))) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, fun _ ↦ by simp⟩
  | @insert i J' hi ih =>
    obtain ⟨idx, v, hiv⟩ := isSegment_vanHamBit k i (hA i (Finset.mem_insert_self i J'))
    obtain ⟨L', hnd, hmem, hiff⟩ := ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    refine ⟨(⟨i, idx⟩, v) :: L', ?_, ?_, fun x ↦ ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hcontra ↦ hi ?_, hnd⟩
      rcases List.mem_map.mp hcontra with ⟨p, hp, hpeq⟩
      have hp1 : p.1.1 = i := congrArg Sigma.fst hpeq
      exact hp1 ▸ hmem p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Finset.mem_insert_self i J'
      · exact Finset.mem_insert_of_mem (hmem p hp')
    · refine ⟨?_, ?_⟩
      · rw [Finset.forall_mem_insert, List.forall_mem_cons, hiv x, (hiff x).1]
      · simp only [Finset.mem_insert, exists_eq_or_imp, List.mem_cons, hiv x, (hiff x).2]

private lemma isPartialNestedCanalizing_of_conjDisjList {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) (J_c J_d : Finset (Fin n)) (hdisj : Disjoint J_c J_d)
    (C : (i : Fin n) → Finset (Fin (k i))) (hC : ∀ i ∈ J_c, IsSegment (C i))
    (D : (j : Fin n) → Finset (Fin (k j))) (hD : ∀ j ∈ J_d, IsSegment (D j))
    (g : ((i : Fin n) → Fin (k i)) → Bool)
    (hg : ∀ x, g x = true ↔ (∀ i ∈ J_c, x i ∈ C i) ∧ (∃ j ∈ J_d, x j ∈ D j)) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
      (fun y ↦ g (vanHamInv k hk y.1)) := by
  classical
  obtain ⟨L_c, hnd_c, hmem_c, hiff_c⟩ := exists_vanHamList_of_segments J_c C hC
  obtain ⟨L_d, hnd_d, hmem_d, hiff_d⟩ := exists_vanHamList_of_segments J_d D hD
  have hdisjL : List.Disjoint (L_c.map Prod.fst) (L_d.map Prod.fst) := by
    intro q hq1 hq2
    rcases List.mem_map.mp hq1 with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hq2 with ⟨p', hp', hpp'⟩
    have hc := hmem_c p hp
    have hd : p.1.1 ∈ J_d := (congrArg Sigma.fst hpp') ▸ hmem_d p' hp'
    exact Finset.disjoint_left.mp hdisj hc hd
  rw [BooleanFunction.isPartialNestedCanalizing_iff_peel]
  refine isPartialNCPeel_conjDisj L_c.length (admissibleSet k)
    (fun y ↦ g (vanHamInv k hk y.1)) L_c L_d rfl hnd_c hnd_d hdisjL fun y ↦ ?_
  have hy := vanHamMap_vanHamInv k hk y.1 y.2
  rw [hg (vanHamInv k hk y.1), (hiff_c _).1, (hiff_d _).2]
  simp only [hy]

/-- **Situation (c)** Booleanization preservation: if `f` has structure
`(S)` at `i₀` with segment `B₂` such that `B₁ ∪ B₂` is either all of `Fin (k i₀)` or a segment,
and the context `φ` is a conjunction-disjunction of segment conditions over disjoint `J_conj` and
`J_disj` (avoiding `i₀`), then both threshold components of the Van Ham Booleanization of `f` are
partial nested canalizing on `admissibleSet k`. -/
theorem structureS_disj_booleanize_isPartialNC {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (hB₂ : IsSegment B₂)
    (hB₁₂ : B₁ ∪ B₂ = Finset.univ ∨ IsSegment (B₁ ∪ B₂))
    (J_conj J_disj : Finset (Fin n)) (hi₀c : i₀ ∉ J_conj) (hi₀d : i₀ ∉ J_disj)
    (hdisj : Disjoint J_conj J_disj)
    (A : (i : Fin n) → Finset (Fin (k i))) (hA : ∀ i ∈ J_conj, IsSegment (A i))
    (D : (j : Fin n) → Finset (Fin (k j))) (hD : ∀ j ∈ J_disj, IsSegment (D j))
    (hf : HasStructureS f i₀ B₁ B₂
      (fun x ↦ (∀ i ∈ J_conj, x i ∈ A i) ∧ (∃ j ∈ J_disj, x j ∈ D j))) :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
      (booleanizeFun hk f a) := by
  rintro ⟨a, ha⟩
  interval_cases a
  · have hge1 : ∀ x, decide (1 ≤ (f x).1) = true ↔
        x i₀ ∈ B₁ ∪ B₂ ∧ (∀ i ∈ J_conj, x i ∈ A i) ∧ (∃ j ∈ J_disj, x j ∈ D j) := fun x ↦ by
      have hlt := (f x).2
      have hfx_ge : 1 ≤ (f x).1 ↔ f x = 1 ∨ f x = 2 := by
        refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
        · by_cases h1 : (f x).1 = 1
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext (by omega))
        · rcases h with h | h <;> rw [h] <;> decide
      have h12 := hf.2.2 x
      rw [decide_eq_true_iff, hfx_ge, h12.1, h12.2, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · rintro (⟨hb1, hc, hd⟩ | ⟨hb2, hc, hd⟩)
        · exact ⟨Or.inl hb1, hc, hd⟩
        · exact ⟨Or.inr hb2, hc, hd⟩
      · rintro ⟨hb1 | hb2, hc, hd⟩
        · exact Or.inl ⟨hb1, hc, hd⟩
        · exact Or.inr ⟨hb2, hc, hd⟩
    rw [show booleanizeFun hk f ⟨0, ha⟩ =
      fun y ↦ decide (1 ≤ (f (vanHamInv k hk y.1)).1) from booleanizeFun_def hk f ⟨0, ha⟩]
    rcases hB₁₂ with huniv | hseg
    · refine isPartialNestedCanalizing_of_conjDisjList hk J_conj J_disj hdisj A hA D hD
        (fun x ↦ decide (1 ≤ (f x).1)) fun x ↦ ?_
      rw [hge1 x, huniv]; simp
    · refine isPartialNestedCanalizing_of_conjDisjList hk (insert i₀ J_conj) J_disj
        (Finset.disjoint_insert_left.mpr ⟨hi₀d, hdisj⟩) (Function.update A i₀ (B₁ ∪ B₂))
        (fun i hi ↦ ?_) D hD (fun x ↦ decide (1 ≤ (f x).1)) fun x ↦ ?_
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using hseg
        · rw [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi'))]; exact hA i hi'
      · rw [hge1 x, Finset.forall_mem_insert, Function.update_self, ← and_assoc]
        refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ Iff.intro (fun hall i hi ↦ ?_)
          (fun hall i hi ↦ ?_)
        · rw [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi))]; exact hall i hi
        · have hi' := hall i hi
          rwa [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi))] at hi'
  · rw [show booleanizeFun hk f ⟨1, ha⟩ =
      fun y ↦ decide (2 ≤ (f (vanHamInv k hk y.1)).1) from booleanizeFun_def hk f ⟨1, ha⟩]
    refine isPartialNestedCanalizing_of_conjDisjList hk (insert i₀ J_conj) J_disj
      (Finset.disjoint_insert_left.mpr ⟨hi₀d, hdisj⟩) (Function.update A i₀ B₂)
      (fun i hi ↦ ?_) D hD (fun x ↦ decide (2 ≤ (f x).1)) fun x ↦ ?_
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · simpa using hB₂
      · rw [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi'))]; exact hA i hi'
    · have hlt := (f x).2
      have hfx_ge : 2 ≤ (f x).1 ↔ f x = 2 :=
        ⟨fun hle ↦ Fin.ext (by omega), fun h ↦ by rw [h]; decide⟩
      rw [decide_eq_true_iff, hfx_ge, (hf.2.2 x).2, Finset.forall_mem_insert, Function.update_self,
        ← and_assoc]
      refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ Iff.intro (fun hall i hi ↦ ?_)
        (fun hall i hi ↦ ?_)
      · rw [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi))]; exact hall i hi
      · have hi' := hall i hi
        rwa [Function.update_of_ne (fun (h : i = i₀) ↦ hi₀c (h ▸ hi))] at hi'

end SituationC

/-! ### Biological Witnesses of Situations (a), (b), and (c) via Structure `(S)` -/

section BiologicalWitnesses

open BioRule

private lemma isSegment_Iic_val {m : ℕ} (u : Fin m) (hu : u.1 + 1 < m) :
    IsSegment (Finset.Iic u) := by
  rw [isSegment_iff]
  refine ⟨⟨u, Finset.mem_Iic.mpr le_rfl⟩, fun heq ↦ ?_, Or.inl ⟨u, rfl⟩⟩
  have hmem : (⟨u.1 + 1, hu⟩ : Fin m) ∈ Finset.Iic u := heq ▸ Finset.mem_univ _
  rw [Finset.mem_Iic, Fin.le_def] at hmem; dsimp at hmem; omega

private lemma isSegment_Ici_val {m : ℕ} (l : Fin m) (hl : 0 < l.1) :
    IsSegment (Finset.Ici l) := by
  rw [isSegment_iff]
  refine ⟨⟨l, Finset.mem_Ici.mpr le_rfl⟩, fun heq ↦ ?_, Or.inr ⟨l, rfl⟩⟩
  have hmem : (⟨0, by omega⟩ : Fin m) ∈ Finset.Ici l := heq ▸ Finset.mem_univ _
  rw [Finset.mem_Ici, Fin.le_def] at hmem; dsimp at hmem; omega

/-- Threshold segment `{0, 1}` (`CHEK ≠ 2`) for `E2F3` on coordinate `0` (`Fin 3`). -/
def e2f3S0 : Finset (Fin (e2f3Arities 0)) := Finset.Iic ⟨1, by decide⟩

/-- Definitional unfolding of `e2f3S0`. -/
lemma e2f3S0_def : e2f3S0 = Finset.Iic ⟨1, by decide⟩ := rfl

/-- Conjunctive segment family on non-regulator coordinates of `E2F3` (`¬RB1`, `RAS`). -/
def e2f3A (i : Fin 3) : Finset (Fin (e2f3Arities i)) := match i with
  | 0 => Finset.Iic ⟨0, by decide⟩
  | 1 => Finset.Iic ⟨0, by decide⟩
  | 2 => Finset.Ici ⟨1, by decide⟩

/-- Definitional unfolding of `e2f3A`. -/
lemma e2f3A_def (i : Fin 3) : e2f3A i = match i with
  | 0 => Finset.Iic ⟨0, by decide⟩
  | 1 => Finset.Iic ⟨0, by decide⟩
  | 2 => Finset.Ici ⟨1, by decide⟩ := rfl

/-- `e2f3Rule` satisfies structural pattern `(S)` at coordinate `0` with segment `e2f3S0` and
conjunctive segment context `∀ i ≠ 0, x i ∈ e2f3A i`. -/
theorem hasStructureS_e2f3Rule :
    HasStructureS e2f3Rule 0 e2f3S0 e2f3S0ᶜ (fun x ↦ ∀ i ≠ 0, x i ∈ e2f3A i) := by
  refine ⟨disjoint_compl_right, fun x u ↦ ?_, fun x ↦ ?_⟩
  · constructor <;> intro h i hi <;> simpa [Function.update_of_ne hi] using h i hi
  · have hctx : (∀ i ≠ (0 : Fin 3), x i ∈ e2f3A i) ↔ ((x 1).1 = 0 ∧ (x 2).1 = 1) := by
      have h1 : x 1 ∈ e2f3A 1 ↔ (x 1).1 = 0 := by
        rw [e2f3A_def, Finset.mem_Iic, Fin.le_def]; dsimp; omega
      have h2 : x 2 ∈ e2f3A 2 ↔ (x 2).1 = 1 := by
        have hx2 := (x 2).2
        rw [e2f3A_def, Finset.mem_Ici, Fin.le_def]; dsimp at hx2 ⊢; omega
      refine ⟨fun h ↦ ⟨h1.mp (h 1 (by decide)), h2.mp (h 2 (by decide))⟩,
        fun ⟨ha, hb⟩ i hi ↦ ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact h1.mpr ha
      · exact h2.mpr hb
    have h0 : x 0 ∈ e2f3S0 ↔ (x 0).1 ≠ 2 := by
      have hx0 := (x 0).2
      rw [e2f3S0_def, Finset.mem_Iic, Fin.le_def]; dsimp at hx0 ⊢; omega
    have h0c : x 0 ∈ e2f3S0ᶜ ↔ (x 0).1 = 2 := by
      rw [Finset.mem_compl, h0, not_not]
    dsimp only
    rw [hctx, h0, h0c]
    dsimp only [e2f3Rule]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `e2f3Rule` is multivalued NC (`IsMixedNC`) via Situation (a) (`structureS_conj_isMixedNC`). -/
theorem structureS_e2f3Rule_isMixedNC : IsMixedNC (Nat.zero_lt_succ 2) e2f3Rule := by
  refine structureS_conj_isMixedNC (Nat.zero_lt_succ 2) 0 e2f3S0
    (isSegment_Iic_val ⟨1, by decide⟩ (by decide)) e2f3A (fun i hi ↦ ?_)
    hasStructureS_e2f3Rule
  fin_cases i
  · exact absurd rfl hi
  · exact isSegment_Iic_val ⟨0, by decide⟩ (by decide)
  · exact isSegment_Ici_val ⟨1, by decide⟩ (by decide)

/-- Context segment `{0}` on each coordinate `i : Fin 6` for `Stat92E`. -/
def stat92eA (i : Fin 6) : Finset (Fin (stat92eArities i)) :=
  Finset.Iic ⟨0, stat92eArities_pos i⟩

/-- Definitional unfolding of `stat92eA`. -/
lemma stat92eA_def (i : Fin 6) : stat92eA i = Finset.Iic ⟨0, stat92eArities_pos i⟩ := rfl

/-- `stat92eRule` satisfies structural pattern `(S)` at coordinate `0` (`Hop`) with `B₁ = {1}`,
`B₂ = {2}`, and conjunctive segment context `∀ j ∈ univ.erase 0, x j ∈ stat92eA j`. -/
theorem hasStructureS_stat92eRule :
    HasStructureS stat92eRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩}
      (fun x ↦ ∀ j ∈ Finset.univ.erase 0, x j ∈ stat92eA j) := by
  refine ⟨by decide, fun x u ↦ ?_, fun x ↦ ?_⟩
  · constructor <;> intro h j hj <;>
      simpa [Function.update_of_ne (Finset.mem_erase.mp hj).1] using h j hj
  · have hctx : (∀ j ∈ (Finset.univ.erase 0 : Finset (Fin 6)), x j ∈ stat92eA j) ↔
        ((x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ (x 5).1 = 0) := by
      have hj : ∀ j : Fin 6, x j ∈ stat92eA j ↔ (x j).1 = 0 := fun j ↦ by
        rw [stat92eA_def, Finset.mem_Iic, Fin.le_def]; dsimp; omega
      constructor
      · intro h
        exact ⟨(hj 1).mp (h 1 (by decide)), (hj 2).mp (h 2 (by decide)),
          (hj 3).mp (h 3 (by decide)), (hj 4).mp (h 4 (by decide)), (hj 5).mp (h 5 (by decide))⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩ j hj'
        have hne0 : j ≠ 0 := (Finset.mem_erase.mp hj').1
        fin_cases j
        · exact absurd rfl hne0
        · exact (hj 1).mpr h1
        · exact (hj 2).mpr h2
        · exact (hj 3).mpr h3
        · exact (hj 4).mpr h4
        · exact (hj 5).mpr h5
    have h1 : x 0 ∈ ({⟨1, by decide⟩} : Finset (Fin (stat92eArities 0))) ↔ (x 0).1 = 1 := by
      rw [Finset.mem_singleton, Fin.ext_iff]
    have h2 : x 0 ∈ ({⟨2, by decide⟩} : Finset (Fin (stat92eArities 0))) ↔ (x 0).1 = 2 := by
      rw [Finset.mem_singleton, Fin.ext_iff]
    dsimp only
    rw [hctx, h1, h2]
    dsimp only [stat92eRule]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `stat92eRule` is SNC, not multivalued NC, WNC, and Booleanized partial NC via Situation (b)
(`structureS_conj_multivalued_snc_not_nc`). -/
theorem structureS_stat92eRule_snc_not_nc :
    IsSoftlyNestedCanalizingFun stat92eRule ∧
      ¬ IsMixedNC (Nat.zero_lt_succ 5) stat92eRule ∧
      IsWeaklyNestedCanalizingFun stat92eRule ∧
      (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet stat92eArities)
        (booleanizeFun stat92eArities_pos stat92eRule a)) := by
  refine structureS_conj_multivalued_snc_not_nc (Nat.zero_lt_succ 5) stat92eArities_pos 0
    ({⟨1, by decide⟩} : Finset (Fin (stat92eArities 0)))
    ({⟨2, by decide⟩} : Finset (Fin (stat92eArities 0)))
    ⟨⟨1, by decide⟩, Finset.mem_singleton_self _⟩
    ⟨⟨2, by decide⟩, Finset.mem_singleton_self _⟩
    ⟨⟨0, by decide⟩,
      fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val (Finset.mem_singleton.mp h); omega,
      fun h ↦ by have : (0 : ℕ) = 2 := congrArg Fin.val (Finset.mem_singleton.mp h); omega⟩
    (Finset.univ.erase 0) (Finset.notMem_erase 0 _)
    stat92eA (fun i hi ↦ ?_) hasStructureS_stat92eRule
  have hne0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  exact isSegment_Iic_val ⟨0, stat92eArities_pos i⟩
    (by fin_cases i <;> first | exact absurd rfl hne0 | decide)

/-- Conjunctive context segment family on coordinates of `IL4R`. -/
def il4rA (i : Fin 4) : Finset (Fin (il4rArities i)) :=
  Finset.Ici ⟨1, by fin_cases i <;> decide⟩

/-- Definitional unfolding of `il4rA`. -/
lemma il4rA_def (i : Fin 4) : il4rA i = Finset.Ici ⟨1, by fin_cases i <;> decide⟩ := rfl

/-- Disjunctive context segment family on coordinates of `IL4R`. -/
def il4rD (j : Fin 4) : Finset (Fin (il4rArities j)) :=
  Finset.Ici ⟨1, by fin_cases j <;> decide⟩

/-- Definitional unfolding of `il4rD`. -/
lemma il4rD_def (j : Fin 4) : il4rD j = Finset.Ici ⟨1, by fin_cases j <;> decide⟩ := rfl

/-- `il4rRule` satisfies structural pattern `(S)` at coordinate `0` (`IL4RA`) with `B₁ = {1}`,
`B₂ = {2}`, and conjunction-disjunction context `x 1 ∈ il4rA 1 ∧ (x 2 ∈ il4rD 2 ∨ x 3 ∈ il4rD 3)`.
-/
theorem hasStructureS_il4rRule :
    HasStructureS il4rRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩}
      (fun x ↦ (∀ i ∈ ({1} : Finset (Fin 4)), x i ∈ il4rA i) ∧
        (∃ j ∈ ({2, 3} : Finset (Fin 4)), x j ∈ il4rD j)) := by
  refine ⟨by decide, fun x u ↦ ?_, fun x ↦ ?_⟩
  · constructor <;> rintro ⟨hc, j, hj, hd⟩ <;> refine ⟨fun i hi ↦ ?_, j, hj, ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hi; simpa [Function.update_of_ne] using hc 1 (by simp)
    · have hj0 : j ≠ 0 := by
        rcases Finset.mem_insert.mp hj with rfl | h
        · decide
        · rw [Finset.mem_singleton.mp h]; decide
      simpa [Function.update_of_ne hj0] using hd
    · obtain rfl := Finset.mem_singleton.mp hi; simpa [Function.update_of_ne] using hc 1 (by simp)
    · have hj0 : j ≠ 0 := by
        rcases Finset.mem_insert.mp hj with rfl | h
        · decide
        · rw [Finset.mem_singleton.mp h]; decide
      simpa [Function.update_of_ne hj0] using hd
  · have hx1 := (x 1).2; have hx2 := (x 2).2; have hx3 := (x 3).2
    have hconj : (∀ i ∈ ({1} : Finset (Fin 4)), x i ∈ il4rA i) ↔ (x 1).1 = 1 := by
      simp only [Finset.mem_singleton, forall_eq, il4rA_def, Finset.mem_Ici, Fin.le_def]
      dsimp at hx1 ⊢; omega
    have hdisj : (∃ j ∈ ({2, 3} : Finset (Fin 4)), x j ∈ il4rD j) ↔
        ((x 2).1 = 1 ∨ (x 3).1 = 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
        il4rD_def, Finset.mem_Ici, Fin.le_def]
      dsimp at hx2 hx3 ⊢; omega
    have h01 : x 0 ∈ ({⟨1, by decide⟩} : Finset (Fin (il4rArities 0))) ↔ (x 0).1 = 1 := by
      rw [Finset.mem_singleton, Fin.ext_iff]
    have h02 : x 0 ∈ ({⟨2, by decide⟩} : Finset (Fin (il4rArities 0))) ↔ (x 0).1 = 2 := by
      rw [Finset.mem_singleton, Fin.ext_iff]
    dsimp only
    rw [hconj, hdisj, h01, h02]
    dsimp only [il4rRule]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `il4rRule` is not WNC yet both Van Ham Booleanized threshold components are partial NC via
Situation (c) (`structureS_disj_not_wnc`, `structureS_disj_booleanize_isPartialNC`). -/
theorem structureS_il4rRule_not_wnc_bool_nc :
    ¬ IsWeaklyNestedCanalizingFun il4rRule ∧
      (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il4rArities)
        (booleanizeFun il4rArities_pos il4rRule a)) := by
  have hseg2 : IsSegment ({⟨2, by decide⟩} : Finset (Fin (il4rArities 0))) := by
    rw [show ({⟨2, by decide⟩} : Finset (Fin (il4rArities 0))) =
      Finset.Ici ⟨2, by decide⟩ from by decide]
    exact isSegment_Ici_val ⟨2, by decide⟩ (by decide)
  have hseg12 : IsSegment
      (({⟨1, by decide⟩} ∪ {⟨2, by decide⟩} : Finset (Fin (il4rArities 0)))) := by
    rw [show ({⟨1, by decide⟩} ∪ {⟨2, by decide⟩} : Finset (Fin (il4rArities 0))) =
      Finset.Ici ⟨1, by decide⟩ from by decide]
    exact isSegment_Ici_val ⟨1, by decide⟩ (by decide)
  have hsegA : ∀ i ∈ ({1} : Finset (Fin 4)), IsSegment (il4rA i) := fun i hi ↦ by
    obtain rfl := Finset.mem_singleton.mp hi
    exact isSegment_Ici_val ⟨1, by decide⟩ (by decide)
  have hsegD : ∀ j ∈ ({2, 3} : Finset (Fin 4)), IsSegment (il4rD j) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact isSegment_Ici_val ⟨1, by decide⟩ (by decide)
  refine ⟨?_, ?_⟩
  · exact structureS_disj_not_wnc il4rArities_pos 0 {⟨1, by decide⟩} {⟨2, by decide⟩}
      ⟨⟨1, by decide⟩, Finset.mem_singleton_self _⟩
      ⟨⟨2, by decide⟩, Finset.mem_singleton_self _⟩ {1} {2, 3}
      (by decide) (by decide) (by decide) il4rA (fun i hi ↦ (hsegA i hi).1)
      il4rD (fun j hj ↦ ⟨(hsegD j hj).1, (hsegD j hj).2.1⟩) 2 3
      (by simp) (by simp) (by decide) hasStructureS_il4rRule
  · exact structureS_disj_booleanize_isPartialNC il4rArities_pos 0 {⟨1, by decide⟩}
      {⟨2, by decide⟩} hseg2 (Or.inr hseg12) {1} {2, 3} (by decide) (by decide) (by decide)
      il4rA hsegA il4rD hsegD hasStructureS_il4rRule

end BiologicalWitnesses

end Papers.arxiv_2305_13766
