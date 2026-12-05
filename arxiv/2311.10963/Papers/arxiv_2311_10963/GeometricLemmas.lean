module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10963.OracleMetric

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Geometric Oracle Lemmas (Appendix A: Lemmas 1 and 2)

Formalizes Lemma 1 (`lem:one`, `main.tex:863-875`) and Lemma 2 (`lem:two`, `main.tex:900-912`) of
Wilson Wu, "Learning Deterministic Finite Automata from Confidence Oracles" (`arXiv:2311.10963`).

## Main definitions

- `DiffersOnSingleTransition`: two DFAs over the same state type sharing start and accepting states
  and differing on at most one transition `(t, a)`.
- `IsShortestAccessString`: `v` reaches state `t` in `A` and has minimum length among all strings
  reaching `t`.

## Main results

- `langDist_leftQuotient_le`: `d_Q(u⁻¹ L₁, u⁻¹ L₂) ≤ (λ |α|)^{|u|} d_Q(L₁, L₂)`.
- `lemma_one`, `lemma_one_of_leftQuotient_eq`: Lemma 1 (`lem:one`) of the source paper.
- `lemma_two_literal_counterexample`: concrete disproof of the literal `(λ⁻¹ - 1)⁻¹` constant in
  Lemma 2 under the standing convergence assumption `λ > 1`.
- `lemma_two_repaired_tight`, `lemma_two_repaired`: sharp repair of Lemma 2 replacing
  `(λ⁻¹ - 1)⁻¹` by `|α|⁻¹ (λ - 1)⁻¹ ≤ (λ - 1)⁻¹`, proved via telescoping along visits to `(t, a)`.
- `lemma_two_repaired_sharp`: concrete 3-state DFA family attaining equality in `lemma_two_repaired`
  for every `λ > 1`.
-/

public section

namespace Papers.arxiv_2311_10963

section LemmaOne

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Left-quotient scaling bound under a geometric oracle (`main.tex:878-888`):
`d_Q(u⁻¹ L₁, u⁻¹ L₂) ≤ (λ |α|)^{|u|} d_Q(L₁, L₂)`. -/
theorem langDist_leftQuotient_le {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (L₁ L₂ : Language α) (u : List α) :
    langDist Q (L₁.leftQuotient u) (L₂.leftQuotient u) ≤
      (lam * (Fintype.card α : ℝ)) ^ u.length * langDist Q L₁ L₂ := by
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hbase_pos : 0 < lam * (Fintype.card α : ℝ) := mul_pos (by linarith) hcard
  have hpow_pos : 0 < (lam * (Fintype.card α : ℝ)) ^ u.length := pow_pos hbase_pos u.length
  set S₁ : Set (List α) :=
    symmDiff (langSet (L₁.leftQuotient u)) (langSet (L₂.leftQuotient u))
  set S₂ : Set (List α) := symmDiff (langSet L₁) (langSet L₂)
  have hmem_iff : ∀ y : List α, y ∈ S₁ ↔ u ++ y ∈ S₂ := by
    intro y
    simp only [S₁, S₂, Set.mem_symmDiff, mem_langSet, Language.mem_leftQuotient]
  have hf_sum : Summable (fun y : List α ↦
      ((lam * (Fintype.card α : ℝ)) ^ u.length)⁻¹ *
        S₁.indicator (fun z ↦ |Q.score z|) y) :=
    (hQ.indicator S₁).mul_left _
  have hg_sum : Summable (S₂.indicator fun x ↦ |Q.score x|) := hQ.indicator S₂
  have hle_inj :
      ∑' y : List α,
          ((lam * (Fintype.card α : ℝ)) ^ u.length)⁻¹ *
            S₁.indicator (fun z ↦ |Q.score z|) y ≤
        ∑' x : List α, S₂.indicator (fun z ↦ |Q.score z|) x := by
    refine hf_sum.tsum_le_tsum_of_inj (u ++ ·) (List.append_right_injective u) ?_ ?_ hg_sum
    · intro x _
      by_cases hx : x ∈ S₂ <;> simp [Set.indicator, hx, abs_nonneg]
    · intro y
      by_cases hy : y ∈ S₁
      · have huy : u ++ y ∈ S₂ := (hmem_iff y).mp hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem huy, hgeom y, hgeom (u ++ y),
          List.length_append, pow_add, mul_inv]
      · have huy : u ++ y ∉ S₂ := fun h ↦ hy ((hmem_iff y).mpr h)
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem huy]
  rw [tsum_mul_left] at hle_inj
  have hdist : ((lam * (Fintype.card α : ℝ)) ^ u.length)⁻¹ *
      langDist Q (L₁.leftQuotient u) (L₂.leftQuotient u) ≤ langDist Q L₁ L₂ := hle_inj
  have hmul := mul_le_mul_of_nonneg_left hdist (le_of_lt hpow_pos)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow_pos), one_mul] at hmul

/-- Symmetric max-length version of Lemma 1: for any `u, v` with `|u|, |v| ≤ m`,
`d_Q(u⁻¹ L₂, v⁻¹ L₂) ≤ 2 (λ |α|)^m d_Q(L₁, L₂) + d_Q(u⁻¹ L₁, v⁻¹ L₁)`. -/
theorem lemma_one_of_le {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (L₁ L₂ : Language α) {u v : List α} {m : ℕ} (hu : u.length ≤ m) (hv : v.length ≤ m) :
    langDist Q (L₂.leftQuotient u) (L₂.leftQuotient v) ≤
      2 * (lam * (Fintype.card α : ℝ)) ^ m * langDist Q L₁ L₂ +
        langDist Q (L₁.leftQuotient u) (L₁.leftQuotient v) := by
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hbase_ge : 1 ≤ lam * (Fintype.card α : ℝ) := by nlinarith
  have hpow_u : (lam * (Fintype.card α : ℝ)) ^ u.length ≤ (lam * (Fintype.card α : ℝ)) ^ m :=
    pow_le_pow_right₀ hbase_ge hu
  have hpow_v : (lam * (Fintype.card α : ℝ)) ^ v.length ≤ (lam * (Fintype.card α : ℝ)) ^ m :=
    pow_le_pow_right₀ hbase_ge hv
  have htri1 := langDist_triangle hQ (L₂.leftQuotient u) (L₁.leftQuotient u) (L₂.leftQuotient v)
  have htri2 := langDist_triangle hQ (L₁.leftQuotient u) (L₁.leftQuotient v) (L₂.leftQuotient v)
  have hdu := langDist_leftQuotient_le hgeom hlam L₁ L₂ u
  have hdv := langDist_leftQuotient_le hgeom hlam L₁ L₂ v
  rw [langDist_comm Q (L₂.leftQuotient u) (L₁.leftQuotient u)] at htri1
  have hnn : 0 ≤ langDist Q L₁ L₂ := langDist_nonneg Q L₁ L₂
  have hu' : langDist Q (L₁.leftQuotient u) (L₂.leftQuotient u) ≤
      (lam * (Fintype.card α : ℝ)) ^ m * langDist Q L₁ L₂ :=
    hdu.trans (mul_le_mul_of_nonneg_right hpow_u hnn)
  have hv' : langDist Q (L₁.leftQuotient v) (L₂.leftQuotient v) ≤
      (lam * (Fintype.card α : ℝ)) ^ m * langDist Q L₁ L₂ :=
    hdv.trans (mul_le_mul_of_nonneg_right hpow_v hnn)
  linarith

/-- **Lemma 1** (`lem:one`, `main.tex:863-875`): for any languages `L₁, L₂` and strings `u, v` with
`|v| ≤ |u|`, `d_Q(u⁻¹ L₂, v⁻¹ L₂) ≤ 2 (λ |α|)^{|u|} d_Q(L₁, L₂) + d_Q(u⁻¹ L₁, v⁻¹ L₁)`. -/
theorem lemma_one {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (L₁ L₂ : Language α) {u v : List α} (huv : v.length ≤ u.length) :
    langDist Q (L₂.leftQuotient u) (L₂.leftQuotient v) ≤
      2 * (lam * (Fintype.card α : ℝ)) ^ u.length * langDist Q L₁ L₂ +
        langDist Q (L₁.leftQuotient u) (L₁.leftQuotient v) :=
  lemma_one_of_le hgeom hlam L₁ L₂ le_rfl huv

/-- Specialization of **Lemma 1** (`main.tex:871-874`): when `u⁻¹ L₁ = v⁻¹ L₁` and `|v| ≤ |u|`,
`d_Q(u⁻¹ L₂, v⁻¹ L₂) ≤ 2 (λ |α|)^{|u|} d_Q(L₁, L₂)`. -/
theorem lemma_one_of_leftQuotient_eq {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    (L₁ L₂ : Language α) {u v : List α} (huv : v.length ≤ u.length)
    (heq : L₁.leftQuotient u = L₁.leftQuotient v) :
    langDist Q (L₂.leftQuotient u) (L₂.leftQuotient v) ≤
      2 * (lam * (Fintype.card α : ℝ)) ^ u.length * langDist Q L₁ L₂ := by
  have h := lemma_one hgeom hlam L₁ L₂ huv
  rw [heq, langDist_self, add_zero] at h
  exact h

end LemmaOne

section LemmaTwo

variable {α σ : Type*}

/-- Two DFAs over the same state type `σ` sharing start and accepting states and differing on at
most the single transition `(t, a)`, where `A.step t a = s` and `A'.step t a = s'`
(`main.tex:902-906`). -/
@[expose]
def DiffersOnSingleTransition (A A' : DFA α σ) (t s s' : σ) (a : α) : Prop :=
  A'.start = A.start ∧
    A'.accept = A.accept ∧
    A.step t a = s ∧
    A'.step t a = s' ∧
    ∀ (q : σ) (c : α), (q ≠ t ∨ c ≠ a) → A'.step q c = A.step q c

/-- `v` is a shortest access string to state `t` in `A` (`main.tex:908`). -/
@[expose]
def IsShortestAccessString (A : DFA α σ) (t : σ) (v : List α) : Prop :=
  A.eval v = t ∧ ∀ x : List α, A.eval x = t → v.length ≤ x.length

/-- Telescoping decomposition along visits to the modified edge `(t, a)` in `A'`. -/
private lemma mem_symmDiff_singleTransition_decompose
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a)
    (q : σ) (w : List α)
    (hw : w ∈ symmDiff (langSet (A.acceptsFrom q)) (langSet (A'.acceptsFrom q))) :
    ∃ x y : List α,
      w = x ++ a :: y ∧
        A'.evalFrom q x = t ∧
        y ∈ symmDiff (langSet (A.acceptsFrom s)) (langSet (A.acceptsFrom s')) := by
  rcases hdiff with ⟨_, hacc, hstepA, hstepA', hagree⟩
  induction w generalizing q with
  | nil =>
    exfalso
    rcases hw with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact h2 (by simpa [mem_langSet, DFA.mem_acceptsFrom, hacc] using h1)
    · exact h1 (by simpa [mem_langSet, DFA.mem_acceptsFrom, hacc] using h2)
  | cons c w' ih =>
    by_cases htc : q = t ∧ c = a
    · rcases htc with ⟨hq, hc⟩
      have hw' : w' ∈ symmDiff (langSet (A.acceptsFrom s)) (langSet (A'.acceptsFrom s')) := by
        simpa [Set.mem_symmDiff, mem_langSet, DFA.mem_acceptsFrom, DFA.evalFrom_cons,
          hq, hc, hstepA, hstepA'] using hw
      by_cases hs : w' ∈ symmDiff (langSet (A.acceptsFrom s)) (langSet (A.acceptsFrom s'))
      · exact ⟨[], w', by simp [hc], by simp [hq], hs⟩
      · have hs' : w' ∈ symmDiff (langSet (A.acceptsFrom s')) (langSet (A'.acceptsFrom s')) := by
          by_cases h1 : w' ∈ A.acceptsFrom s
          · have h2 : w' ∉ A'.acceptsFrom s' := by
              rcases hw' with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact False.elim (h h1)
            have h3 : w' ∈ A.acceptsFrom s' := by
              by_contra h3
              exact hs (Or.inl ⟨h1, h3⟩)
            exact Or.inl ⟨h3, h2⟩
          · have h2 : w' ∈ A'.acceptsFrom s' := by
              rcases hw' with ⟨h, _⟩ | ⟨h, _⟩
              · exact False.elim (h1 h)
              · exact h
            have h3 : w' ∉ A.acceptsFrom s' := fun h3 ↦ hs (Or.inr ⟨h3, h1⟩)
            exact Or.inr ⟨h2, h3⟩
        rcases ih s' hs' with ⟨x, y, rfl, hx, hy⟩
        exact ⟨a :: x, y, by simp [hc], by simpa [DFA.evalFrom_cons, hq, hstepA'] using hx, hy⟩
    · have hne : q ≠ t ∨ c ≠ a := by
        by_cases hqt : q = t
        · exact Or.inr fun hca ↦ htc ⟨hqt, hca⟩
        · exact Or.inl hqt
      have hst : A'.step q c = A.step q c := hagree q c hne
      have hw' : w' ∈ symmDiff (langSet (A.acceptsFrom (A.step q c)))
          (langSet (A'.acceptsFrom (A.step q c))) := by
        simpa [Set.mem_symmDiff, mem_langSet, DFA.mem_acceptsFrom, DFA.evalFrom_cons, hst] using hw
      rcases ih (A.step q c) hw' with ⟨x, y, rfl, hx, hy⟩
      exact ⟨c :: x, y, rfl, by simpa [DFA.evalFrom_cons, hst] using hx, hy⟩

/-- If no proper prefix of `x` reaches `t` in `A'`, then `A'` and `A` agree on `x`. -/
private lemma eval_eq_of_no_proper_prefix_hit
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a) (x : List α)
    (hno : ∀ p r : List α, p ++ r = x → r ≠ [] → A'.eval p ≠ t) :
    A'.eval x = A.eval x := by
  rcases hdiff with ⟨hstart, _, _, _, hagree⟩
  induction x using List.reverseRecOn with
  | nil =>
    simp [DFA.eval_nil, hstart]
  | append_singleton p c ih =>
    have hp_ne : A'.eval p ≠ t := hno p [c] rfl (by simp)
    have hp_eq : A'.eval p = A.eval p := by
      refine ih fun p' r' hpr hr' ↦ ?_
      refine hno p' (r' ++ [c]) (by rw [← List.append_assoc, hpr]) (by simp)
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hp_eq]
    exact hagree (A.eval p) c (Or.inl (hp_eq ▸ hp_ne))

/-- Any string reaching `t` in `A'` has length at least that of a shortest access string to `t`
in `A`. -/
private lemma shortest_access_le_eval'_length
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a)
    {v : List α} (hv : IsShortestAccessString A t v) :
    ∀ x : List α, A'.eval x = t → v.length ≤ x.length := by
  intro x
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    by_cases hhit : ∃ p r : List α, p ++ r = x ∧ r ≠ [] ∧ A'.eval p = t
    · rcases hhit with ⟨p, r, hpr, hr, hp⟩
      have hplt : p.length < n := by
        have hpos : 0 < r.length := List.length_pos_of_ne_nil hr
        have hsum : p.length + r.length = n := by rw [← List.length_append, hpr, hlen]
        omega
      exact (ih p.length hplt p rfl hp).trans (le_of_lt (hlen ▸ hplt))
    · have hno : ∀ p r : List α, p ++ r = x → r ≠ [] → A'.eval p ≠ t := by
        intro p r hpr hr hp
        exact hhit ⟨p, r, hpr, hr, hp⟩
      have heq : A'.eval x = A.eval x := eval_eq_of_no_proper_prefix_hit hdiff x hno
      exact hlen ▸ hv.2 x (heq ▸ hx)

/-- Tail geometric sum over all words of length at least `m`:
`∑'_{x : |x| ≥ m} ((λ |α|)^{|x| + 1})⁻¹ = (|α| * (λ - 1) * λ^m)⁻¹`. -/
private lemma geom_tsum_ge_len_succ [Fintype α] [Nonempty α] {lam : ℝ} (hlam : 1 < lam) (m : ℕ) :
    Summable (fun x : List α ↦
        ({z : List α | m ≤ z.length}).indicator
          (fun z ↦ ((lam * (Fintype.card α : ℝ)) ^ (z.length + 1))⁻¹) x) ∧
      (∑' x : List α,
        ({z : List α | m ≤ z.length}).indicator
          (fun z ↦ ((lam * (Fintype.card α : ℝ)) ^ (z.length + 1))⁻¹) x) =
        ((Fintype.card α : ℝ) * (lam - 1) * lam ^ m)⁻¹ := by
  let Q₀ : ConfidenceOracle α := mkGeometricOracle (0 : Language α) lam (le_of_lt hlam)
  have hgeom₀ : IsGeometricOracle Q₀ lam :=
    mkGeometricOracle_isGeometric (0 : Language α) (le_of_lt hlam)
  have hQ₀ : Q₀.IsSummable := hgeom₀.isSummable hlam
  have hbase_ne : lam * (Fintype.card α : ℝ) ≠ 0 := by
    have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α)
    exact ne_of_gt (mul_pos (by linarith) hcard)
  let c : ℝ := (lam * (Fintype.card α : ℝ))⁻¹
  have hfn_eq : (fun x : List α ↦
        ({z : List α | m ≤ z.length}).indicator
          (fun z ↦ ((lam * (Fintype.card α : ℝ)) ^ (z.length + 1))⁻¹) x) =
      fun x : List α ↦
        c * ({z : List α | m ≤ z.length}).indicator (fun z ↦ |Q₀.score z|) x := by
    ext x
    by_cases hx : m ≤ x.length
    · simp only [Set.indicator_of_mem (show x ∈ {z : List α | m ≤ z.length} from hx),
        hgeom₀ x, c, pow_succ', mul_inv]
    · simp [Set.indicator_of_notMem (show x ∉ {z : List α | m ≤ z.length} from hx)]
  rw [hfn_eq]
  have hsum : Summable (fun x : List α ↦
      c * ({z : List α | m ≤ z.length}).indicator (fun z ↦ |Q₀.score z|) x) :=
    (hQ₀.indicator _).mul_left c
  refine ⟨hsum, ?_⟩
  rw [tsum_mul_left]
  have hmeas : (∑' x : List α,
      ({z : List α | m ≤ z.length}).indicator (fun z ↦ |Q₀.score z|) x) =
      lam / ((lam - 1) * lam ^ m) := by
    cases m with
    | zero =>
      have huniv : {z : List α | 0 ≤ z.length} = Set.univ := by ext z; simp
      rw [huniv, ← oracleMeasure_eq_tsum_indicator]
      simpa using geom_oracleMeasure_univ hgeom₀ hlam
    | succ m' =>
      have hset : {z : List α | m' + 1 ≤ z.length} = {z : List α | m' < z.length} := by
        ext z; simp
      rw [hset]
      have htail := geom_tail_measure hgeom₀ hlam m'
      rw [oracleMeasure_eq_tsum_indicator] at htail
      rw [htail]
      have hlam0 : lam ≠ 0 := by linarith
      have hsub0 : lam - 1 ≠ 0 := by linarith
      have hpow0 : lam ^ m' ≠ 0 := pow_ne_zero m' hlam0
      field_simp [hlam0, hsub0, hpow0]
      ring
  rw [hmeas]
  have hlam0 : lam ≠ 0 := by linarith
  have hsub0 : lam - 1 ≠ 0 := by linarith
  have hcard0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow0 : lam ^ m ≠ 0 := pow_ne_zero m hlam0
  simp only [c]
  field_simp [hlam0, hsub0, hcard0, hpow0]

/-- **Repaired Lemma 2 (tight form, `lem:two`, `main.tex:900-912`)**:
for DFAs `A, A'` differing only on `(t, a)` with `A.step t a = s`, `A'.step t a = s'`, access
strings `u, u'` to `s, s'` in `A`, and shortest access string `v` to `t` in `A`,
`d_Q(A, A') ≤ |α|⁻¹ (λ - 1)⁻¹ λ^{-|v|} d_Q(u⁻¹ A, (u')⁻¹ A)`. -/
theorem lemma_two_repaired_tight [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a)
    {u u' v : List α}
    (hu : A.eval u = s) (hu' : A.eval u' = s')
    (hv : IsShortestAccessString A t v) :
    langDist Q A.accepts A'.accepts ≤
      ((Fintype.card α : ℝ) : ℝ)⁻¹ * (lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
        langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
  classical
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  set S : Set (List α) := symmDiff (langSet A.accepts) (langSet A'.accepts)
  set D : Set (List α) := symmDiff (langSet (A.acceptsFrom s)) (langSet (A.acceptsFrom s'))
  have hDq : langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') =
      oracleMeasure Q D := by
    rw [langDist_eq_oracleMeasure, Language.leftQuotient_accepts_apply,
      Language.leftQuotient_accepts_apply, hu, hu']
  rw [hDq]
  have hdec : ∀ w : S, ∃ p : List α × List α,
      p.1 ++ a :: p.2 = w.1 ∧ v.length ≤ p.1.length ∧ p.2 ∈ D := by
    intro ⟨w, hw⟩
    have hw' : w ∈ symmDiff (langSet (A.acceptsFrom A.start))
        (langSet (A'.acceptsFrom A.start)) := by
      have hst : A'.start = A.start := hdiff.1
      simpa [S, DFA.accepts, hst] using hw
    rcases mem_symmDiff_singleTransition_decompose hdiff A.start w hw' with ⟨x, y, hxy, hx, hy⟩
    have hx' : A'.eval x = t := by simpa [DFA.eval, hdiff.1] using hx
    exact ⟨⟨x, y⟩, hxy.symm, shortest_access_le_eval'_length hdiff hv x hx', hy⟩
  let g : S → List α × List α := fun w ↦ Classical.choose (hdec w)
  have hg_spec : ∀ w : S, (g w).1 ++ a :: (g w).2 = w.1 ∧
      v.length ≤ (g w).1.length ∧ (g w).2 ∈ D :=
    fun w ↦ Classical.choose_spec (hdec w)
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ heq
    apply Subtype.ext
    rw [← (hg_spec w₁).1, ← (hg_spec w₂).1, heq]
  let f₁ : List α → ℝ :=
    ({z : List α | v.length ≤ z.length}).indicator
      (fun z ↦ ((lam * (Fintype.card α : ℝ)) ^ (z.length + 1))⁻¹)
  let f₂ : List α → ℝ := D.indicator (fun y ↦ |Q.score y|)
  have hf₁_info := geom_tsum_ge_len_succ (α := α) hlam v.length
  have hf₁_sum : Summable f₁ := hf₁_info.1
  have hf₁_eq : ∑' x : List α, f₁ x = ((Fintype.card α : ℝ) * (lam - 1) * lam ^ v.length)⁻¹ :=
    hf₁_info.2
  have hf₂_sum : Summable f₂ := hQ.indicator D
  have hf₁_nn : ∀ x : List α, 0 ≤ f₁ x := fun x ↦ by
    by_cases hx : v.length ≤ x.length
    · simp only [f₁, Set.indicator_of_mem (show x ∈ {z : List α | v.length ≤ z.length} from hx)]
      have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
      exact inv_nonneg.mpr (pow_nonneg (by nlinarith) _)
    · simp [f₁, Set.indicator_of_notMem (show x ∉ {z : List α | v.length ≤ z.length} from hx)]
  have hf₂_nn : ∀ y : List α, 0 ≤ f₂ y := fun y ↦ by
    by_cases hy : y ∈ D <;> simp [f₂, hy, abs_nonneg]
  have hprod_sum : Summable (fun p : List α × List α ↦ f₁ p.1 * f₂ p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf₁_nn p.1) (hf₂_nn p.2))]
    refine ⟨fun x ↦ hf₂_sum.mul_left (f₁ x), ?_⟩
    simpa only [tsum_mul_left] using hf₁_sum.mul_right (∑' y : List α, f₂ y)
  have hS_sum : Summable (fun w : S ↦ |Q.score w.1|) :=
    hQ.comp_injective Subtype.val_injective
  have hS_eq : langDist Q A.accepts A'.accepts = ∑' w : S, |Q.score w.1| := by
    rw [langDist_eq_oracleMeasure, oracleMeasure_eq_tsum_subtype]
  rw [hS_eq]
  have hle_prod : ∑' w : S, |Q.score w.1| ≤ ∑' p : List α × List α, f₁ p.1 * f₂ p.2 := by
    refine hS_sum.tsum_le_tsum_of_inj g hg_inj ?_ ?_ hprod_sum
    · intro p _
      exact mul_nonneg (hf₁_nn p.1) (hf₂_nn p.2)
    · intro w
      rcases hg_spec w with ⟨heq, hlen, hmem⟩
      rw [← heq, hgeom ((g w).1 ++ a :: (g w).2), List.length_append, List.length_cons]
      have hlen_eq : (g w).1.length + ((g w).2.length + 1) =
          ((g w).1.length + 1) + (g w).2.length := by omega
      rw [hlen_eq, pow_add, mul_inv]
      simp only [f₁, f₂,
        Set.indicator_of_mem (show (g w).1 ∈ {z : List α | v.length ≤ z.length} from hlen),
        Set.indicator_of_mem hmem, hgeom (g w).2]
      exact le_rfl
  have hfactor : ∑' p : List α × List α, f₁ p.1 * f₂ p.2 =
      (∑' x : List α, f₁ x) * (∑' y : List α, f₂ y) := by
    rw [hprod_sum.tsum_prod' (fun x ↦ hf₂_sum.mul_left (f₁ x))]
    simp only [tsum_mul_left, tsum_mul_right]
  rw [hfactor, hf₁_eq] at hle_prod
  have hcoeff : ((Fintype.card α : ℝ) * (lam - 1) * lam ^ v.length)⁻¹ =
      (Fintype.card α : ℝ)⁻¹ * (lam - 1)⁻¹ * (lam ^ v.length)⁻¹ := by
    rw [mul_inv, mul_inv]
  rw [hcoeff] at hle_prod
  exact hle_prod

/-- **Repaired Lemma 2** (`lem:two`, `main.tex:900-912`): replacing the erroneous `(λ⁻¹ - 1)⁻¹`
factor with the true geometric-series constant `(λ - 1)⁻¹`,
`d_Q(A, A') ≤ (λ - 1)⁻¹ λ^{-|v|} d_Q(u⁻¹ A, (u')⁻¹ A)`. -/
theorem lemma_two_repaired [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a)
    {u u' v : List α}
    (hu : A.eval u = s) (hu' : A.eval u' = s')
    (hv : IsShortestAccessString A t v) :
    langDist Q A.accepts A'.accepts ≤
      (lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
        langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
  have htight := lemma_two_repaired_tight hgeom hlam hdiff hu hu' hv
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hinv_le : ((Fintype.card α : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard_ge
  have hsub_nn : 0 ≤ (lam - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hpow_nn : 0 ≤ (lam ^ v.length)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have hd_nn : 0 ≤ langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') :=
    langDist_nonneg Q _ _
  have hscale :
      ((Fintype.card α : ℝ))⁻¹ * ((lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
        langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u')) ≤
      1 * ((lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
        langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u')) :=
    mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (mul_nonneg hsub_nn hpow_nn) hd_nn)
  linarith

/-- State-free variant of repaired Lemma 2 useful when `t` is reachable without naming a specific
shortest access string `v` (using `λ^{-|v|} ≤ 1` for `λ > 1`). -/
theorem lemma_two_repaired_unit [Fintype α] [Nonempty α]
    {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam)
    {A A' : DFA α σ} {t s s' : σ} {a : α}
    (hdiff : DiffersOnSingleTransition A A' t s s' a)
    {u u' w : List α}
    (hu : A.eval u = s) (hu' : A.eval u' = s')
    (hw : A.eval w = t) :
    langDist Q A.accepts A'.accepts ≤
      (lam - 1)⁻¹ * langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
  classical
  have hex : ∃ n : ℕ, ∃ x : List α, x.length = n ∧ A.eval x = t := ⟨w.length, w, rfl, hw⟩
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨v, hvlen, hveval⟩
  have hv : IsShortestAccessString A t v :=
    ⟨hveval, fun x hx ↦ hvlen.symm ▸ Nat.find_min' hex ⟨x, rfl, hx⟩⟩
  have hrep := lemma_two_repaired hgeom hlam hdiff hu hu' hv
  have hpow_ge : 1 ≤ lam ^ v.length := one_le_pow₀ (le_of_lt hlam)
  have hinv_le : (lam ^ v.length)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
  have hsub_nn : 0 ≤ (lam - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hd_nn : 0 ≤ langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') :=
    langDist_nonneg Q _ _
  calc
    langDist Q A.accepts A'.accepts
      ≤ (lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
          langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := hrep
    _ ≤ (lam - 1)⁻¹ * 1 *
          langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
        gcongr
    _ = (lam - 1)⁻¹ *
          langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by ring

/-- **Counterexample to the literal inequality in Lemma 2** (`lem:two`, `main.tex:900-912`):
under the standing convergence assumption `Q.IsSummable` with `|Q(x)| = (λ |α|)^{-|x|}` (here
`α = Fin 1`, `λ = 2`), the literal constant `(λ⁻¹ - 1)⁻¹` is strictly negative (`-2`), so the
claimed bound `d_Q(A, A') ≤ (λ⁻¹ - 1)⁻¹ λ^{-|v|} d_Q(u⁻¹ A, (u')⁻¹ A)` fails on concrete 2-state
DFAs satisfying all standing and local hypotheses of Lemma 2. -/
theorem lemma_two_literal_counterexample :
    ∃ (Q : ConfidenceOracle (Fin 1)) (lam : ℝ)
      (A A' : DFA (Fin 1) (Fin 2)) (t s s' : Fin 2) (a : Fin 1) (u u' v : List (Fin 1)),
      0 < lam ∧
      Q.IsSummable ∧
      IsGeometricOracle Q lam ∧
      DiffersOnSingleTransition A A' t s s' a ∧
      A.eval u = s ∧
      A.eval u' = s' ∧
      IsShortestAccessString A t v ∧
      ¬ (langDist Q A.accepts A'.accepts ≤
          (lam⁻¹ - 1)⁻¹ * (lam ^ v.length)⁻¹ *
            langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u')) := by
  let Q : ConfidenceOracle (Fin 1) := mkGeometricOracle Set.univ 2 (by norm_num)
  let A : DFA (Fin 1) (Fin 2) :=
    { step := fun _ _ ↦ (1 : Fin 2)
      start := 0
      accept := {(1 : Fin 2)} }
  let A' : DFA (Fin 1) (Fin 2) :=
    { step := fun q _ ↦ if q = 0 then (0 : Fin 2) else (1 : Fin 2)
      start := 0
      accept := {(1 : Fin 2)} }
  refine ⟨Q, 2, A, A', 0, 1, 0, 0, [0], [], [], by norm_num, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · exact (mkGeometricOracle_isGeometric Set.univ (by norm_num)).isSummable (by norm_num)
  · exact mkGeometricOracle_isGeometric Set.univ (by norm_num)
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro q c hqc
    rcases hqc with hq | hc
    · simp [A, A', hq]
    · exact False.elim (hc (Subsingleton.elim c 0))
  · exact ⟨rfl, fun _ _ ↦ Nat.zero_le _⟩
  · have hgeom : IsGeometricOracle Q 2 := mkGeometricOracle_isGeometric Set.univ (by norm_num)
    have hQ : Q.IsSummable := hgeom.isSummable (by norm_num)
    have hmem : ([] : List (Fin 1)) ∈
        symmDiff (langSet (A.accepts.leftQuotient [0]))
          (langSet (A.accepts.leftQuotient [])) := by
      refine Or.inl ⟨?_, ?_⟩
      · change ([0] ++ ([] : List (Fin 1))) ∈ A.accepts
        simp [DFA.mem_accepts, DFA.eval, A]
      · change (([] : List (Fin 1)) ++ []) ∈ A.accepts → False
        simp [DFA.mem_accepts, DFA.eval, A]
    have hpos : 0 < langDist Q (A.accepts.leftQuotient [0]) (A.accepts.leftQuotient []) := by
      have hle : |Q.score []| ≤
          langDist Q (A.accepts.leftQuotient [0]) (A.accepts.leftQuotient []) :=
        abs_score_le_oracleMeasure hQ hmem
      have h0 : |Q.score []| = 1 := by simp [hgeom []]
      linarith
    have hnn : 0 ≤ langDist Q A.accepts A'.accepts := langDist_nonneg Q _ _
    have hconst : ((2 : ℝ)⁻¹ - 1)⁻¹ * ((2 : ℝ) ^ ([] : List (Fin 1)).length)⁻¹ = -2 := by
      norm_num
    rw [hconst]
    linarith

/-- **Sharpness of repaired Lemma 2**: for every `λ > 1`, there exist 3-state DFAs `A, A'` over
`Fin 1` satisfying all hypotheses of Lemma 2 for which equality holds in `lemma_two_repaired`. -/
theorem lemma_two_repaired_sharp {lam : ℝ} (hlam : 1 < lam) :
    ∃ (Q : ConfidenceOracle (Fin 1))
      (A A' : DFA (Fin 1) (Fin 3)) (t s s' : Fin 3) (a : Fin 1) (u u' v : List (Fin 1)),
      IsGeometricOracle Q lam ∧
      DiffersOnSingleTransition A A' t s s' a ∧
      A.eval u = s ∧
      A.eval u' = s' ∧
      IsShortestAccessString A t v ∧
      langDist Q A.accepts A'.accepts =
        (lam - 1)⁻¹ * (lam ^ v.length)⁻¹ *
          langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
  let Q : ConfidenceOracle (Fin 1) := mkGeometricOracle Set.univ lam (le_of_lt hlam)
  let A : DFA (Fin 1) (Fin 3) :=
    { step := fun q _ ↦ if q = 0 then (1 : Fin 3) else (2 : Fin 3)
      start := 0
      accept := {(2 : Fin 3)} }
  let A' : DFA (Fin 1) (Fin 3) :=
    { step := fun q _ ↦ if q = 0 then (0 : Fin 3) else (2 : Fin 3)
      start := 0
      accept := {(2 : Fin 3)} }
  have hgeom : IsGeometricOracle Q lam := mkGeometricOracle_isGeometric Set.univ (le_of_lt hlam)
  refine ⟨Q, A, A', 0, 1, 0, 0, [0], [], [], hgeom, ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro q c hqc
    rcases hqc with hq | hc
    · simp [A, A', hq]
    · exact False.elim (hc (Subsingleton.elim c 0))
  · exact ⟨rfl, fun _ _ ↦ Nat.zero_le _⟩
  · have hA_acc : ∀ x : List (Fin 1), x ∈ A.accepts ↔ 2 ≤ x.length := by
      intro x
      cases x with
      | nil => simp [DFA.mem_accepts, DFA.eval, A]
      | cons c₁ xs₁ =>
        cases xs₁ with
        | nil => simp [DFA.mem_accepts, DFA.eval, A]
        | cons c₂ xs₂ =>
          have hstay : ∀ ys : List (Fin 1), A.evalFrom (2 : Fin 3) ys = 2 := by
            intro ys
            induction ys with
            | nil => rfl
            | cons _ _ ih => simp [DFA.evalFrom_cons, A, ih]
          simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, A, hstay]
    have hA'_acc : ∀ x : List (Fin 1), x ∉ A'.accepts := by
      intro x
      have hstay : ∀ ys : List (Fin 1), A'.evalFrom (0 : Fin 3) ys = 0 := by
        intro ys
        induction ys with
        | nil => rfl
        | cons _ _ ih => simp [DFA.evalFrom_cons, A', ih]
      simp [DFA.mem_accepts, DFA.eval, hstay, A']
    have hlhs_set : symmDiff (langSet A.accepts) (langSet A'.accepts) =
        {x : List (Fin 1) | 1 < x.length} := by
      ext x
      simp only [Set.mem_symmDiff, mem_langSet, hA_acc, hA'_acc, not_false_eq_true,
        and_true, false_and, or_false, Set.mem_ofPred_eq]
      omega
    have hlhs : langDist Q A.accepts A'.accepts = (lam * (lam - 1))⁻¹ := by
      rw [langDist_eq_oracleMeasure, hlhs_set]
      simpa using geom_tail_measure hgeom hlam 1
    have hrhs_set :
        symmDiff (langSet (A.accepts.leftQuotient [0]))
          (langSet (A.accepts.leftQuotient [])) = {([0] : List (Fin 1))} := by
      ext x
      simp only [Set.mem_symmDiff, mem_langSet, Language.mem_leftQuotient, hA_acc,
        List.length_append, List.length_cons, List.length_nil, zero_add, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hlen : x.length = 1 := by omega
          cases x with
          | nil => simp at hlen
          | cons c xs =>
            cases xs with
            | nil => simp [Subsingleton.elim c 0]
            | cons _ _ => simp at hlen
        · omega
      · rintro rfl
        left
        norm_num
    have hrhs : langDist Q (A.accepts.leftQuotient [0]) (A.accepts.leftQuotient []) = lam⁻¹ := by
      rw [langDist_eq_oracleMeasure, hrhs_set]
      have hfin : ({([0] : List (Fin 1))} : Set (List (Fin 1))) =
          (({[0]} : Finset (List (Fin 1))) : Set (List (Fin 1))) := by simp
      rw [hfin, oracleMeasure_finset]
      simp [hgeom [0]]
    rw [hlhs, hrhs]
    have hlam0 : lam ≠ 0 := by linarith
    have hsub0 : lam - 1 ≠ 0 := by linarith
    simp only [List.length_nil, pow_zero]
    field_simp [hlam0, hsub0]

end LemmaTwo

end Papers.arxiv_2311_10963
