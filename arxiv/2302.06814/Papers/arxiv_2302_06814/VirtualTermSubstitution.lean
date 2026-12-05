module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.SignInvariant

/-!
# Virtual Term Substitution (Section 2)

Formalization of Section 2 (`sec:VTS`, `main.tex:211-243`) of Davenport–Tonks–Uncu
(`arXiv:2302.06814`):

- **Definition 1** (`defn:virtual-substitution`, `main.tex:232-234`): sign-deciding semantics
  for exact, infinitesimal (`t ± ε`), and extremal (`± ∞`) structural test-points.
- **Recursive VTS** (`main.tex:236`): structural recursion of virtual substitution across
  arbitrary quantifier-free Boolean combinations.
- **Equation `eq:VTS`** (`main.tex:238`): existential quantifier elimination via a finite
  guarded elimination set `∃ x, Φ(x, y) ↔ ⋁_{(γᵢ, tᵢ) ∈ E} (γᵢ ∧ Φ[x // tᵢ])`.
- **Universal elimination by negation** (`main.tex:240`): `∀ x, Φ(x) ↔ ¬ ∃ x, ¬ Φ(x)` and its
  conjunctive VTS form.
- **Root-covering completeness & constructive linear/quadratic VTS** (`main.tex:214, 220-228`):
  general completeness of `{-∞} ∪ {(r, r + ε) | r root}` for any degree, instantiated for
  linear (Weispfenning 1988) and quadratic (Weispfenning 1997) formulas together with explicit
  constructive linear VTS substitution formulas.
-/

public section

open Filter MvPolynomial Set Topology

namespace Papers.arxiv_2302_06814

/-! ### Sign-deciding test-points (exact, infinitesimal `± ε`, and extremal `± ∞`) -/

/-- A structural test-point `t` *decides polynomial signs* if whenever its guard holds at `a`,
the filter `t.pointFilter a` is nontrivial (`NeBot`) and every polynomial `p ∈ ℝ[x₁, …, xₙ, x]`
eventually has a constant sign (`= 0`, `< 0`, or `> 0`) along `t.pointFilter a`. -/
def TestPoint.DecidesPolys {n : ℕ} (t : TestPoint n) : Prop :=
  ∀ a : Fin n → ℝ, t.guard.Holds a →
    (t.pointFilter a).NeBot ∧
    ∀ p : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ᶠ x in t.pointFilter a, MvPolynomial.eval (Fin.snoc a x) p = 0) ∨
      (∀ᶠ x in t.pointFilter a, MvPolynomial.eval (Fin.snoc a x) p < 0) ∨
      (∀ᶠ x in t.pointFilter a, 0 < MvPolynomial.eval (Fin.snoc a x) p)

private lemma eq_C_mul_X_add_C_of_deg_le_one {R : Type*} [CommRing R] (q : Polynomial R)
    (hq : q.natDegree ≤ 1) :
    q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hgt : q.natDegree < k + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma univariate_sign_eventually_nhdsGT (q : Polynomial ℝ) (r : ℝ) :
    (∀ᶠ x in 𝓝[>] r, q.eval x = 0) ∨
    (∀ᶠ x in 𝓝[>] r, q.eval x < 0) ∨
    (∀ᶠ x in 𝓝[>] r, 0 < q.eval x) := by
  classical
  by_cases hq : q = 0
  · left
    exact Eventually.of_forall fun x ↦ by simp [hq]
  · let rootsAbove : Finset ℝ := q.roots.toFinset.filter (r < ·)
    have hδ : ∃ δ > 0, ∀ x ∈ Ioo r (r + δ), q.eval x ≠ 0 := by
      by_cases hne : rootsAbove.Nonempty
      · let m := rootsAbove.min' hne
        have hm_mem : m ∈ rootsAbove := Finset.min'_mem rootsAbove hne
        have hrm : r < m := (Finset.mem_filter.mp hm_mem).2
        refine ⟨m - r, sub_pos.mpr hrm, fun x hx hzero ↦ ?_⟩
        have hxroot : x ∈ rootsAbove := by
          refine Finset.mem_filter.mpr ⟨?_, hx.1⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hzero
        have hle : m ≤ x := Finset.min'_le rootsAbove x hxroot
        linarith [hx.2]
      · refine ⟨1, zero_lt_one, fun x hx hzero ↦ hne ⟨x, ?_⟩⟩
        refine Finset.mem_filter.mpr ⟨?_, hx.1⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hzero
    obtain ⟨δ, hδpos, hne0⟩ := hδ
    have hconn : IsPreconnected (Ioo r (r + δ)) := isPreconnected_Ioo
    have hsi : TauCeti.SignInvariant (fun x ↦ q.eval x) (Ioo r (r + δ)) :=
      hconn.signInvariant q.continuous.continuousOn hne0
    have hmem : Ioo r (r + δ) ∈ 𝓝[>] r := Ioo_mem_nhdsGT (by linarith)
    let x₀ := r + δ / 2
    have hx₀ : x₀ ∈ Ioo r (r + δ) := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    rcases lt_trichotomy (q.eval x₀) 0 with hlt | heq | hgt
    · right; left
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      have hs := (TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀
      exact (RelOp.lt.holds_iff_of_sign_eq hs).mpr hlt
    · exact (hne0 x₀ hx₀ heq).elim
    · right; right
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      have hs := (TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀
      exact (RelOp.gt.holds_iff_of_sign_eq hs).mpr hgt

private lemma univariate_sign_eventually_nhdsLT (q : Polynomial ℝ) (r : ℝ) :
    (∀ᶠ x in 𝓝[<] r, q.eval x = 0) ∨
    (∀ᶠ x in 𝓝[<] r, q.eval x < 0) ∨
    (∀ᶠ x in 𝓝[<] r, 0 < q.eval x) := by
  classical
  by_cases hq : q = 0
  · left
    exact Eventually.of_forall fun x ↦ by simp [hq]
  · let rootsBelow : Finset ℝ := q.roots.toFinset.filter (· < r)
    have hδ : ∃ δ > 0, ∀ x ∈ Ioo (r - δ) r, q.eval x ≠ 0 := by
      by_cases hne : rootsBelow.Nonempty
      · let m := rootsBelow.max' hne
        have hm_mem : m ∈ rootsBelow := Finset.max'_mem rootsBelow hne
        have hmr : m < r := (Finset.mem_filter.mp hm_mem).2
        refine ⟨r - m, sub_pos.mpr hmr, fun x hx hzero ↦ ?_⟩
        have hxroot : x ∈ rootsBelow := by
          refine Finset.mem_filter.mpr ⟨?_, hx.2⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hzero
        have hle : x ≤ m := Finset.le_max' rootsBelow x hxroot
        linarith [hx.1]
      · refine ⟨1, zero_lt_one, fun x hx hzero ↦ hne ⟨x, ?_⟩⟩
        refine Finset.mem_filter.mpr ⟨?_, hx.2⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hzero
    obtain ⟨δ, hδpos, hne0⟩ := hδ
    have hconn : IsPreconnected (Ioo (r - δ) r) := isPreconnected_Ioo
    have hsi : TauCeti.SignInvariant (fun x ↦ q.eval x) (Ioo (r - δ) r) :=
      hconn.signInvariant q.continuous.continuousOn hne0
    have hmem : Ioo (r - δ) r ∈ 𝓝[<] r := Ioo_mem_nhdsLT (by linarith)
    let x₀ := r - δ / 2
    have hx₀ : x₀ ∈ Ioo (r - δ) r := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    rcases lt_trichotomy (q.eval x₀) 0 with hlt | heq | hgt
    · right; left
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      have hs := (TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀
      exact (RelOp.lt.holds_iff_of_sign_eq hs).mpr hlt
    · exact (hne0 x₀ hx₀ heq).elim
    · right; right
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      have hs := (TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀
      exact (RelOp.gt.holds_iff_of_sign_eq hs).mpr hgt

private lemma univariate_sign_eventually_atTop (q : Polynomial ℝ) :
    (∀ᶠ x in atTop, q.eval x = 0) ∨
    (∀ᶠ x in atTop, q.eval x < 0) ∨
    (∀ᶠ x in atTop, 0 < q.eval x) := by
  classical
  by_cases hq : q = 0
  · left
    exact Eventually.of_forall fun x ↦ by simp [hq]
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Ioi M, q.eval x ≠ 0 := by
      by_cases hne : q.roots.toFinset.Nonempty
      · refine ⟨q.roots.toFinset.max' hne, fun x hx hzero ↦ ?_⟩
        have hxmem : x ∈ q.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hzero
        exact not_le_of_gt hx (Finset.le_max' _ x hxmem)
      · refine ⟨0, fun x _ hzero ↦ hne ⟨x, ?_⟩⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hzero
    have hsi : TauCeti.SignInvariant (fun x ↦ q.eval x) (Ioi M) :=
      isPreconnected_Ioi.signInvariant q.continuous.continuousOn hM
    have hmem : Ioi M ∈ (atTop : Filter ℝ) := Ioi_mem_atTop M
    let x₀ := M + 1
    have hx₀ : x₀ ∈ Ioi M := by simp [x₀]
    rcases lt_trichotomy (q.eval x₀) 0 with hlt | heq | hgt
    · right; left
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      exact (RelOp.lt.holds_iff_of_sign_eq ((TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀)).mpr hlt
    · exact (hM x₀ hx₀ heq).elim
    · right; right
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      exact (RelOp.gt.holds_iff_of_sign_eq ((TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀)).mpr hgt

private lemma univariate_sign_eventually_atBot (q : Polynomial ℝ) :
    (∀ᶠ x in atBot, q.eval x = 0) ∨
    (∀ᶠ x in atBot, q.eval x < 0) ∨
    (∀ᶠ x in atBot, 0 < q.eval x) := by
  classical
  by_cases hq : q = 0
  · left
    exact Eventually.of_forall fun x ↦ by simp [hq]
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Iio M, q.eval x ≠ 0 := by
      by_cases hne : q.roots.toFinset.Nonempty
      · refine ⟨q.roots.toFinset.min' hne, fun x hx hzero ↦ ?_⟩
        have hxmem : x ∈ q.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hzero
        exact not_le_of_gt hx (Finset.min'_le _ x hxmem)
      · refine ⟨0, fun x _ hzero ↦ hne ⟨x, ?_⟩⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hzero
    have hsi : TauCeti.SignInvariant (fun x ↦ q.eval x) (Iio M) :=
      isPreconnected_Iio.signInvariant q.continuous.continuousOn hM
    have hmem : Iio M ∈ (atBot : Filter ℝ) := Iio_mem_atBot M
    let x₀ := M - 1
    have hx₀ : x₀ ∈ Iio M := by simp [x₀]
    rcases lt_trichotomy (q.eval x₀) 0 with hlt | heq | hgt
    · right; left
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      exact (RelOp.lt.holds_iff_of_sign_eq ((TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀)).mpr hlt
    · exact (hM x₀ hx₀ heq).elim
    · right; right
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      exact (RelOp.gt.holds_iff_of_sign_eq ((TauCeti.signInvariant_def.mp hsi) x hx x₀ hx₀)).mpr hgt

/-- Exact root test-points decide polynomial signs. -/
theorem TestPoint.decidesPolys_exact {n : ℕ} (γ : RealFormula n) (r : (Fin n → ℝ) → ℝ) :
    (TestPoint.exact γ r).DecidesPolys := by
  intro a _
  rw [TestPoint.exact_pointFilter]
  refine ⟨pure_neBot, fun p ↦ ?_⟩
  rcases lt_trichotomy (MvPolynomial.eval (Fin.snoc a (r a)) p) 0 with h | h | h
  · right; left; simpa using h
  · left; simpa using h
  · right; right; simpa using h

/-- Right-infinitesimal test-points `t + ε` decide polynomial signs. -/
theorem TestPoint.decidesPolys_plusEps {n : ℕ} (γ : RealFormula n) (r : (Fin n → ℝ) → ℝ) :
    (TestPoint.plusEps γ r).DecidesPolys := by
  intro a _
  rw [TestPoint.plusEps_pointFilter]
  refine ⟨nhdsGT_neBot (r a), fun p ↦ ?_⟩
  simpa [eval_map_lastVarEquiv] using
    univariate_sign_eventually_nhdsGT ((lastVarEquiv n p).map (MvPolynomial.eval a)) (r a)

/-- Left-infinitesimal test-points `t - ε` decide polynomial signs. -/
theorem TestPoint.decidesPolys_minusEps {n : ℕ} (γ : RealFormula n) (r : (Fin n → ℝ) → ℝ) :
    (TestPoint.minusEps γ r).DecidesPolys := by
  intro a _
  rw [TestPoint.minusEps_pointFilter]
  refine ⟨nhdsLT_neBot (r a), fun p ↦ ?_⟩
  simpa [eval_map_lastVarEquiv] using
    univariate_sign_eventually_nhdsLT ((lastVarEquiv n p).map (MvPolynomial.eval a)) (r a)

/-- Positive-infinity test-points `+∞` decide polynomial signs. -/
theorem TestPoint.decidesPolys_posInf {n : ℕ} (γ : RealFormula n) :
    (TestPoint.posInf γ).DecidesPolys := by
  intro a _
  rw [TestPoint.posInf_pointFilter]
  refine ⟨atTop_neBot, fun p ↦ ?_⟩
  simpa [eval_map_lastVarEquiv] using
    univariate_sign_eventually_atTop ((lastVarEquiv n p).map (MvPolynomial.eval a))

/-- Negative-infinity test-points `-∞` decide polynomial signs. -/
theorem TestPoint.decidesPolys_negInf {n : ℕ} (γ : RealFormula n) :
    (TestPoint.negInf γ).DecidesPolys := by
  intro a _
  rw [TestPoint.negInf_pointFilter]
  refine ⟨atBot_neBot, fun p ↦ ?_⟩
  simpa [eval_map_lastVarEquiv] using
    univariate_sign_eventually_atBot ((lastVarEquiv n p).map (MvPolynomial.eval a))

/-- Any sign-deciding test-point decides every quantifier-free `RealFormula` (either the
formula holds eventually along `t.pointFilter a` or its negation holds eventually). -/
theorem TestPoint.DecidesPolys.eventually_holds_or_not {n : ℕ} {t : TestPoint n}
    (ht : t.DecidesPolys) {a : Fin n → ℝ} (ha : t.guard.Holds a) (Φ : RealFormula (n + 1)) :
    (∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x)) ∨
    (∀ᶠ x in t.pointFilter a, ¬ Φ.Holds (Fin.snoc a x)) := by
  induction Φ with
  | true => left; exact Eventually.of_forall fun _ ↦ trivial
  | false => right; exact Eventually.of_forall fun _ ↦ id
  | atom p ρ =>
    rcases (ht a ha).2 p with h0 | hlt | hgt
    · cases ρ with
      | eq | le | ge =>
        left; exact h0.mono fun x hx ↦ by simp [hx]
      | ne | lt | gt =>
        right; exact h0.mono fun x hx ↦ by simp [hx]
    · cases ρ with
      | ne | lt | le =>
        left; exact hlt.mono fun x hx ↦ by simp [ne_of_lt hx, hx, le_of_lt hx]
      | eq | gt | ge =>
        right; exact hlt.mono fun x hx ↦ by simp [ne_of_lt hx, not_lt_of_gt hx, not_le_of_gt hx]
    · cases ρ with
      | ne | gt | ge =>
        left; exact hgt.mono fun x hx ↦ by simp [ne_of_gt hx, hx, le_of_lt hx]
      | eq | lt | le =>
        right; exact hgt.mono fun x hx ↦ by simp [ne_of_gt hx, not_lt_of_gt hx, not_le_of_gt hx]
  | not f ih =>
    rcases ih with h | h
    · right; exact h.mono fun x hx ↦ by simp [hx]
    · left; exact h.mono fun x hx ↦ by simp [hx]
  | and f g ihf ihg =>
    rcases ihf with hf | hf
    · rcases ihg with hg | hg
      · left; exact (hf.and hg).mono fun x ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
      · right; exact hg.mono fun x h2 h ↦ h2 h.2
    · right; exact hf.mono fun x h1 h ↦ h1 h.1
  | or f g ihf ihg =>
    rcases ihf with hf | hf
    · left; exact hf.mono fun x h1 ↦ Or.inl h1
    · rcases ihg with hg | hg
      · left; exact hg.mono fun x h2 ↦ Or.inr h2
      · right; exact (hf.and hg).mono fun x ⟨h1, h2⟩ h ↦ h.elim h1 h2

/-- Negation commutes with eventual satisfaction along a sign-deciding test-point. -/
theorem TestPoint.DecidesPolys.eventually_not_iff {n : ℕ} {t : TestPoint n}
    (ht : t.DecidesPolys) {a : Fin n → ℝ} (ha : t.guard.Holds a) (Φ : RealFormula (n + 1)) :
    (∀ᶠ x in t.pointFilter a, ¬ Φ.Holds (Fin.snoc a x)) ↔
      ¬ (∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x)) := by
  have : (t.pointFilter a).NeBot := (ht a ha).1
  constructor
  · intro hnot hpos
    obtain ⟨x, hx1, hx2⟩ := (hnot.and hpos).exists
    exact hx1 hx2
  · intro h
    exact (ht.eventually_holds_or_not ha Φ).resolve_left h

/-- Disjunction commutes with eventual satisfaction along a sign-deciding test-point. -/
theorem TestPoint.DecidesPolys.eventually_or_iff {n : ℕ} {t : TestPoint n}
    (ht : t.DecidesPolys) {a : Fin n → ℝ} (ha : t.guard.Holds a)
    (Φ Ψ : RealFormula (n + 1)) :
    (∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x) ∨ Ψ.Holds (Fin.snoc a x)) ↔
      (∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x)) ∨
      (∀ᶠ x in t.pointFilter a, Ψ.Holds (Fin.snoc a x)) := by
  have : (t.pointFilter a).NeBot := (ht a ha).1
  constructor
  · intro h
    rcases ht.eventually_holds_or_not ha Φ with hΦ | hΦ
    · exact Or.inl hΦ
    · rcases ht.eventually_holds_or_not ha Ψ with hΨ | hΨ
      · exact Or.inr hΨ
      · exfalso
        obtain ⟨x, ⟨hx, hnx⟩, hny⟩ := ((h.and hΦ).and hΨ).exists
        exact hx.elim hnx hny
  · rintro (h | h)
    · exact h.mono fun x hx ↦ Or.inl hx
    · exact h.mono fun x hx ↦ Or.inr hx

/-! ### Recursive VTS (`main.tex:236`) and VTS Elimination (`eq:VTS`, `main.tex:238-240`) -/

/-- Recursive extension of an atomic virtual term substitution `atomSub` across arbitrary
Boolean combinations (`main.tex:236`). -/
@[expose] def recursiveVTS {n : ℕ}
    (atomSub : MvPolynomial (Fin (n + 1)) ℝ → RelOp → RealFormula n) :
    RealFormula (n + 1) → RealFormula n
  | .true => .true
  | .false => .false
  | .atom p ρ => atomSub p ρ
  | .not Φ => .not (recursiveVTS atomSub Φ)
  | .and Φ Ψ => .and (recursiveVTS atomSub Φ) (recursiveVTS atomSub Ψ)
  | .or Φ Ψ => .or (recursiveVTS atomSub Φ) (recursiveVTS atomSub Ψ)

/-- **Recursive VTS preservation theorem (`main.tex:236`, Definition 1)**:
If `t` decides polynomial signs and `atomSub` satisfies Definition 1 on every atomic relation,
then `recursiveVTS atomSub Φ` satisfies Definition 1 on the entire formula `Φ`. -/
theorem isVirtualSubstitution_recursiveVTS {n : ℕ} {t : TestPoint n}
    (ht : t.DecidesPolys)
    (atomSub : MvPolynomial (Fin (n + 1)) ℝ → RelOp → RealFormula n)
    (hatom : ∀ p ρ, IsVirtualSubstitution (.atom p ρ) t (atomSub p ρ))
    (Φ : RealFormula (n + 1)) :
    IsVirtualSubstitution Φ t (recursiveVTS atomSub Φ) := by
  induction Φ with
  | true =>
    rw [isVirtualSubstitution_iff]
    intro a _
    simp [recursiveVTS]
  | false =>
    rw [isVirtualSubstitution_iff]
    intro a ha
    have hnb : (t.pointFilter a).NeBot := (ht a ha).1
    simp [recursiveVTS, hnb.ne]
  | atom p ρ =>
    exact hatom p ρ
  | not f ih =>
    rw [isVirtualSubstitution_iff] at ih ⊢
    intro a ha
    simpa [recursiveVTS, ht.eventually_not_iff ha f] using not_congr (ih a ha)
  | and f g ihf ihg =>
    rw [isVirtualSubstitution_iff] at ihf ihg ⊢
    intro a ha
    simpa [recursiveVTS, eventually_and] using and_congr (ihf a ha) (ihg a ha)
  | or f g ihf ihg =>
    rw [isVirtualSubstitution_iff] at ihf ihg ⊢
    intro a ha
    simpa [recursiveVTS, ht.eventually_or_iff ha f g] using or_congr (ihf a ha) (ihg a ha)

/-- A finite list `E` of structural test-points is a *complete elimination set* for
`Φ : RealFormula (n + 1)` if every guarded test-point filter is nontrivial and every witness
`x ∈ ℝ` of `Φ(a, x)` is captured by at least one guarded test-point `t ∈ E`. -/
def IsCompleteEliminationSet {n : ℕ} (Φ : RealFormula (n + 1))
    (E : List (TestPoint n)) : Prop :=
  (∀ t ∈ E, ∀ a : Fin n → ℝ, t.guard.Holds a → (t.pointFilter a).NeBot) ∧
  ∀ a : Fin n → ℝ, (∃ x : ℝ, Φ.Holds (Fin.snoc a x)) →
    ∃ t ∈ E, t.guard.Holds a ∧ ∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x)

/-- **Equation `eq:VTS` (`main.tex:238`)**: Existential Virtual Term Substitution equivalence.
Given a complete elimination set `E` for `Φ` and valid virtual substitutions `sub t` for each
`t ∈ E`, existential quantification `∃ x, Φ(x, y)` is equivalent to the finite guarded
disjunction `⋁_{(γᵢ, tᵢ) ∈ E} (γᵢ ∧ Φ[x // tᵢ])`. -/
theorem vts_exists_iff {n : ℕ} (Φ : RealFormula (n + 1)) (E : List (TestPoint n))
    (hE : IsCompleteEliminationSet Φ E)
    (sub : TestPoint n → RealFormula n)
    (hsub : ∀ t ∈ E, IsVirtualSubstitution Φ t (sub t))
    (a : Fin n → ℝ) :
    (∃ x : ℝ, Φ.Holds (Fin.snoc a x)) ↔
      (RealFormula.bigOr (E.map fun t ↦ RealFormula.and t.guard (sub t))).Holds a := by
  rw [RealFormula.holds_bigOr_iff]
  constructor
  · intro hex
    obtain ⟨t, htE, hguard, hev⟩ := hE.2 a hex
    refine ⟨RealFormula.and t.guard (sub t), List.mem_map_of_mem htE, hguard, ?_⟩
    exact ((isVirtualSubstitution_iff Φ t (sub t)).mp (hsub t htE) a hguard).mpr hev
  · rintro ⟨ψ, hmem, hψ⟩
    obtain ⟨t, htE, rfl⟩ := List.mem_map.mp hmem
    rcases hψ with ⟨hguard, hsubH⟩
    have hev : ∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x) :=
      ((isVirtualSubstitution_iff Φ t (sub t)).mp (hsub t htE) a hguard).mp hsubH
    have : (t.pointFilter a).NeBot := hE.1 t htE a hguard
    exact hev.exists

/-- **Universal elimination by negation (`main.tex:240`)**: `∀ x, Φ(x) ↔ ¬ ∃ x, ¬ Φ(x)`. -/
theorem vts_forall_iff_not_exists_not {n : ℕ} (Φ : RealFormula (n + 1)) (a : Fin n → ℝ) :
    (∀ x : ℝ, Φ.Holds (Fin.snoc a x)) ↔ ¬ ∃ x : ℝ, (RealFormula.not Φ).Holds (Fin.snoc a x) := by
  simp

/-- Conjunctive VTS equivalence for a universal quantifier obtained by applying Equation `eq:VTS`
to `¬ Φ` and pushing negation through the finite disjunction (`main.tex:240`). -/
theorem vts_forall_iff {n : ℕ} (Φ : RealFormula (n + 1)) (E : List (TestPoint n))
    (hE : IsCompleteEliminationSet (.not Φ) E)
    (hdec : ∀ t ∈ E, t.DecidesPolys)
    (sub : TestPoint n → RealFormula n)
    (hsub : ∀ t ∈ E, IsVirtualSubstitution Φ t (sub t))
    (a : Fin n → ℝ) :
    (∀ x : ℝ, Φ.Holds (Fin.snoc a x)) ↔
      (RealFormula.bigAnd
        (E.map fun t ↦ RealFormula.or (.not t.guard) (sub t))).Holds a := by
  rw [vts_forall_iff_not_exists_not]
  have hsubNot : ∀ t ∈ E, IsVirtualSubstitution (.not Φ) t (.not (sub t)) := by
    intro t htE
    rw [isVirtualSubstitution_iff]
    intro b hb
    have h0 := (isVirtualSubstitution_iff Φ t (sub t)).mp (hsub t htE) b hb
    simpa [(hdec t htE).eventually_not_iff hb Φ] using not_congr h0
  rw [vts_exists_iff (.not Φ) E hE (fun t ↦ .not (sub t)) hsubNot a,
    RealFormula.holds_bigOr_iff, RealFormula.holds_bigAnd_iff]
  constructor
  · intro h ψ hψ
    obtain ⟨t, htE, rfl⟩ := List.mem_map.mp hψ
    simp only [RealFormula.holds_or, RealFormula.holds_not]
    by_contra hcontra
    push Not at hcontra
    exact h ⟨RealFormula.and t.guard (.not (sub t)), List.mem_map_of_mem htE, hcontra.1, hcontra.2⟩
  · rintro h ⟨ψ, hmem, hψ⟩
    obtain ⟨t, htE, rfl⟩ := List.mem_map.mp hmem
    rcases hψ with ⟨hguard, hns⟩
    have hdisj := h (RealFormula.or (.not t.guard) (sub t)) (List.mem_map_of_mem htE)
    simp only [RealFormula.holds_or, RealFormula.holds_not] at hdisj
    exact hdisj.elim (fun hng ↦ hng hguard) hns

/-! ### General root-covering completeness & Weispfenning linear/quadratic VTS -/

/-- **General VTS root-covering completeness theorem**:
If a finite list `E` of sign-deciding test-points contains `-∞` (with trivial guard) and, for
every `a ∈ ℝⁿ` and every real root `r` of every non-vanishing polynomial `p(a, ·)` (`p ∈ Φ.polys`),
`E` contains both an active exact test-point at `r` and an active `+ε` test-point at `r`, then
`E` is a complete elimination set for `Φ`. This covers linear, quadratic, cubic, and higher-degree
VTS uniformly. -/
theorem isCompleteEliminationSet_of_covers_roots {n : ℕ} (Φ : RealFormula (n + 1))
    (E : List (TestPoint n))
    (hdec : ∀ t ∈ E, t.DecidesPolys)
    (hnegInf : ∃ t ∈ E, ∀ a : Fin n → ℝ, t.guard.Holds a ∧ t.pointFilter a = atBot)
    (hroots : ∀ (a : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ), p ∈ Φ.polys →
      ((lastVarEquiv n p).map (MvPolynomial.eval a)) ≠ 0 →
      ∀ r : ℝ, MvPolynomial.eval (Fin.snoc a r) p = 0 →
        (∃ t ∈ E, t.guard.Holds a ∧ t.pointFilter a = pure r) ∧
        (∃ t ∈ E, t.guard.Holds a ∧ t.pointFilter a = 𝓝[>] r)) :
    IsCompleteEliminationSet Φ E := by
  classical
  refine ⟨fun t ht a ha ↦ (hdec t ht a ha).1, fun a ⟨x₀, hx₀⟩ ↦ ?_⟩
  let allRoots : Finset ℝ :=
    Φ.polys.biUnion fun p ↦ ((lastVarEquiv n p).map (MvPolynomial.eval a)).roots.toFinset
  have hmem_allRoots : ∀ {p : MvPolynomial (Fin (n + 1)) ℝ}, p ∈ Φ.polys →
      ((lastVarEquiv n p).map (MvPolynomial.eval a)) ≠ 0 →
      ∀ r : ℝ, MvPolynomial.eval (Fin.snoc a r) p = 0 → r ∈ allRoots := by
    intro p hp hne r hr
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      eval_map_lastVarEquiv]
    exact hr
  -- Case 1: `x₀` is a root of some non-vanishing polynomial in `Φ`.
  by_cases hx₀_root : x₀ ∈ allRoots
  · obtain ⟨p, hp, hr⟩ := Finset.mem_biUnion.mp hx₀_root
    rw [Multiset.mem_toFinset] at hr
    have hne : ((lastVarEquiv n p).map (MvPolynomial.eval a)) ≠ 0 := by
      intro h0
      simp [h0] at hr
    have hev0 : MvPolynomial.eval (Fin.snoc a x₀) p = 0 := by
      rw [← eval_map_lastVarEquiv]
      exact (Polynomial.mem_roots hne).mp hr
    obtain ⟨⟨t, htE, hguard, hfilt⟩, _⟩ := hroots a p hp hne x₀ hev0
    exact ⟨t, htE, hguard, by simpa [hfilt] using hx₀⟩
  -- Helper: on any connected interval `I` containing `x₀` with no points of `allRoots`,
  -- every polynomial in `Φ` is sign-invariant on `I`, so `Φ(a, ·)` holds everywhere on `I`.
  have hinterval : ∀ I : Set ℝ, IsPreconnected I → x₀ ∈ I → (∀ x ∈ I, x ∉ allRoots) →
      ∀ x ∈ I, Φ.Holds (Fin.snoc a x) := by
    intro I hI hx₀I hdisj x hxI
    have hsign : ∀ p ∈ Φ.polys,
        TauCeti.SignInvariant (fun u ↦ MvPolynomial.eval (Fin.snoc a u) p) I := by
      intro p hp
      by_cases hne : ((lastVarEquiv n p).map (MvPolynomial.eval a)) = 0
      · have hzero : ∀ u, MvPolynomial.eval (Fin.snoc a u) p = 0 := fun u ↦ by
          rw [← eval_map_lastVarEquiv, hne, Polynomial.eval_zero]
        exact (TauCeti.signInvariant_const 0).congr fun u _ ↦ (hzero u).symm
      · have hcont : ContinuousOn (fun u ↦ MvPolynomial.eval (Fin.snoc a u) p) I := by
          have : (fun u ↦ MvPolynomial.eval (Fin.snoc a u) p) =
              fun u ↦ ((lastVarEquiv n p).map (MvPolynomial.eval a)).eval u :=
            funext fun u ↦ (eval_map_lastVarEquiv p a u).symm
          rw [this]
          exact ((lastVarEquiv n p).map (MvPolynomial.eval a)).continuous.continuousOn
        exact hI.signInvariant hcont fun u hu h0 ↦ hdisj u hu (hmem_allRoots hp hne u h0)
    have hti : TruthInvariantOn Φ.Holds ((fun u ↦ Fin.snoc a u) '' I) := by
      refine truthInvariantOn_of_signInvariant_polys Φ fun p hp ↦ ?_
      rw [TauCeti.signInvariant_image]
      exact hsign p hp
    exact (hti.iff_of_mem ⟨x, hxI, rfl⟩ ⟨x₀, hx₀I, rfl⟩).mpr hx₀
  -- Case 2: examine roots strictly below `x₀`.
  let below : Finset ℝ := allRoots.filter (· < x₀)
  by_cases hbelow : below.Nonempty
  · let r := below.max' hbelow
    have hr_mem : r ∈ below := Finset.max'_mem below hbelow
    have hr_all : r ∈ allRoots := (Finset.mem_filter.mp hr_mem).1
    have hr_lt : r < x₀ := (Finset.mem_filter.mp hr_mem).2
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr_all
    rw [Multiset.mem_toFinset] at hrp
    have hne : ((lastVarEquiv n p).map (MvPolynomial.eval a)) ≠ 0 := by
      intro h0; simp [h0] at hrp
    have hev0 : MvPolynomial.eval (Fin.snoc a r) p = 0 := by
      rw [← eval_map_lastVarEquiv]
      exact (Polynomial.mem_roots hne).mp hrp
    obtain ⟨_, ⟨t, htE, hguard, hfilt⟩⟩ := hroots a p hp hne r hev0
    have hnoRoots : ∀ u ∈ Ioc r x₀, u ∉ allRoots := by
      intro u hu hu_all
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · have hub : u ∈ below := Finset.mem_filter.mpr ⟨hu_all, hlt⟩
        exact not_le_of_gt hu.1 (Finset.le_max' below u hub)
      · exact hx₀_root hu_all
    have hholds : ∀ u ∈ Ioc r x₀, Φ.Holds (Fin.snoc a u) :=
      hinterval (Ioc r x₀) isPreconnected_Ioc ⟨hr_lt, le_rfl⟩ hnoRoots
    refine ⟨t, htE, hguard, ?_⟩
    rw [hfilt]
    exact Filter.mem_of_superset (Ioc_mem_nhdsGT hr_lt) hholds
  · -- Case 3: no root lies below `x₀`, so `Φ(a, ·)` holds on `(-∞, x₀]`.
    obtain ⟨t, htE, htInf⟩ := hnegInf
    obtain ⟨hguard, hfilt⟩ := htInf a
    have hnoRoots : ∀ u ∈ Iic x₀, u ∉ allRoots := by
      intro u hu hu_all
      rcases lt_or_eq_of_le hu with hlt | rfl
      · exact hbelow ⟨u, Finset.mem_filter.mpr ⟨hu_all, hlt⟩⟩
      · exact hx₀_root hu_all
    have hholds : ∀ u ∈ Iic x₀, Φ.Holds (Fin.snoc a u) :=
      hinterval (Iic x₀) isPreconnected_Iic le_rfl hnoRoots
    refine ⟨t, htE, hguard, ?_⟩
    rw [hfilt]
    exact Filter.mem_of_superset (Iic_mem_atBot x₀) hholds

/-- A formula is *linear in the last variable* if every polynomial in `Φ` has degree at most `1`
in `x_{n+1}` (`main.tex:214`). -/
def RealFormula.IsLinearInLast {n : ℕ} (Φ : RealFormula (n + 1)) : Prop :=
  ∀ p ∈ Φ.polys, (lastVarEquiv n p).natDegree ≤ 1

/-- Constructive finite VTS elimination set for a linear formula (Weispfenning 1988,
`main.tex:214`): `-∞` together with the exact root `-b/a` and infinitesimal `-b/a + ε`
(guarded by `a ≠ 0`) for each polynomial `a x + b` in `Φ`. -/
noncomputable def linearEliminationSet {n : ℕ} (Φ : RealFormula (n + 1)) :
    List (TestPoint n) :=
  TestPoint.negInf ::
    Φ.polys.toList.flatMap fun p ↦
      let q := lastVarEquiv n p
      let a := q.coeff 1
      let b := q.coeff 0
      let γ : RealFormula n := .atom a .ne
      let r : (Fin n → ℝ) → ℝ := fun y ↦ -(MvPolynomial.eval y b) / (MvPolynomial.eval y a)
      [TestPoint.exact γ r, TestPoint.plusEps γ r]

/-- **Linear VTS completeness (Weispfenning 1988, `main.tex:214, 238`)**:
For any formula `Φ` linear in its last variable, `linearEliminationSet Φ` is a complete
elimination set of sign-deciding test-points. -/
theorem isCompleteEliminationSet_linear {n : ℕ} (Φ : RealFormula (n + 1))
    (hlin : Φ.IsLinearInLast) :
    IsCompleteEliminationSet Φ (linearEliminationSet Φ) := by
  refine isCompleteEliminationSet_of_covers_roots Φ (linearEliminationSet Φ) ?_ ?_ ?_
  · intro t ht
    simp only [linearEliminationSet, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | ⟨p, _, rfl | rfl⟩
    · exact TestPoint.decidesPolys_negInf _
    · exact TestPoint.decidesPolys_exact _ _
    · exact TestPoint.decidesPolys_plusEps _ _
  · exact ⟨TestPoint.negInf, List.mem_cons_self, fun _ ↦ ⟨by simp, by simp⟩⟩
  · intro y p hp hne r hr
    have hdeg : (lastVarEquiv n p).natDegree ≤ 1 := hlin p hp
    let q := (lastVarEquiv n p).map (MvPolynomial.eval y)
    have hq_deg : q.natDegree ≤ 1 := Polynomial.natDegree_map_le.trans hdeg
    have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      eq_C_mul_X_add_C_of_deg_le_one q hq_deg
    have hr_eval : q.coeff 1 * r + q.coeff 0 = 0 := by
      have h1 : q.eval r = 0 := by
        simpa [q, eval_map_lastVarEquiv] using hr
      rw [hq_eq] at h1
      simpa using h1
    have hc1 : MvPolynomial.eval y ((lastVarEquiv n p).coeff 1) ≠ 0 := by
      intro h0
      have hc1' : q.coeff 1 = 0 := by simp [q, h0]
      have hc0' : q.coeff 0 = 0 := by simpa [hc1'] using hr_eval
      apply hne
      change q = 0
      rw [hq_eq, hc1', hc0']
      simp
    have hr_val : -(MvPolynomial.eval y ((lastVarEquiv n p).coeff 0)) /
        (MvPolynomial.eval y ((lastVarEquiv n p).coeff 1)) = r := by
      have hc1' : q.coeff 1 = MvPolynomial.eval y ((lastVarEquiv n p).coeff 1) := by simp [q]
      have hc0' : q.coeff 0 = MvPolynomial.eval y ((lastVarEquiv n p).coeff 0) := by simp [q]
      rw [← hc1', ← hc0']
      have hq1 : q.coeff 1 ≠ 0 := hc1' ▸ hc1
      field_simp [hq1]
      linarith
    have hp_list : p ∈ Φ.polys.toList := Finset.mem_toList.mpr hp
    constructor
    · refine ⟨TestPoint.exact (.atom ((lastVarEquiv n p).coeff 1) .ne)
        (fun z ↦ -(MvPolynomial.eval z ((lastVarEquiv n p).coeff 0)) /
          (MvPolynomial.eval z ((lastVarEquiv n p).coeff 1))), ?_, by simpa using hc1, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp_list, by simp⟩)
      · simp [hr_val]
    · refine ⟨TestPoint.plusEps (.atom ((lastVarEquiv n p).coeff 1) .ne)
        (fun z ↦ -(MvPolynomial.eval z ((lastVarEquiv n p).coeff 0)) /
          (MvPolynomial.eval z ((lastVarEquiv n p).coeff 1))), ?_, by simpa using hc1, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp_list, by simp⟩)
      · simp [hr_val]

/-- A formula is *quadratic in the last variable* if every polynomial in `Φ` has degree at most
`2` in `x_{n+1}` (`main.tex:214`). -/
def RealFormula.IsQuadraticInLast {n : ℕ} (Φ : RealFormula (n + 1)) : Prop :=
  ∀ p ∈ Φ.polys, (lastVarEquiv n p).natDegree ≤ 2

/-- Constructive finite VTS elimination set for a quadratic formula (Weispfenning 1997,
`main.tex:214`): `-∞`, linear roots `-c/b` guarded by `a = 0 ∧ b ≠ 0`, and quadratic roots
`(-b ± √(b² - 4ac)) / (2a)` guarded by `a ≠ 0 ∧ b² - 4ac ≥ 0` (together with `+ε` offsets). -/
noncomputable def quadraticEliminationSet {n : ℕ} (Φ : RealFormula (n + 1)) :
    List (TestPoint n) :=
  TestPoint.negInf ::
    Φ.polys.toList.flatMap fun p ↦
      let q := lastVarEquiv n p
      let a := q.coeff 2
      let b := q.coeff 1
      let c := q.coeff 0
      let Δ := b ^ 2 - MvPolynomial.C 4 * a * c
      let γLin : RealFormula n := .and (.atom a .eq) (.atom b .ne)
      let rLin : (Fin n → ℝ) → ℝ := fun y ↦ -(MvPolynomial.eval y c) / (MvPolynomial.eval y b)
      let γQuad : RealFormula n := .and (.atom a .ne) (.atom Δ .ge)
      let rPlus : (Fin n → ℝ) → ℝ := fun y ↦
        (-(MvPolynomial.eval y b) + Real.sqrt (MvPolynomial.eval y Δ)) /
          (2 * MvPolynomial.eval y a)
      let rMinus : (Fin n → ℝ) → ℝ := fun y ↦
        (-(MvPolynomial.eval y b) - Real.sqrt (MvPolynomial.eval y Δ)) /
          (2 * MvPolynomial.eval y a)
      [TestPoint.exact γLin rLin, TestPoint.plusEps γLin rLin,
       TestPoint.exact γQuad rPlus, TestPoint.plusEps γQuad rPlus,
       TestPoint.exact γQuad rMinus, TestPoint.plusEps γQuad rMinus]

/-- **Quadratic VTS completeness (Weispfenning 1997, `main.tex:214, 238`)**:
For any formula `Φ` of degree at most `2` in its last variable, `quadraticEliminationSet Φ` is
a complete elimination set of sign-deciding test-points. -/
theorem isCompleteEliminationSet_quadratic {n : ℕ} (Φ : RealFormula (n + 1))
    (hquad : Φ.IsQuadraticInLast) :
    IsCompleteEliminationSet Φ (quadraticEliminationSet Φ) := by
  refine isCompleteEliminationSet_of_covers_roots Φ (quadraticEliminationSet Φ) ?_ ?_ ?_
  · intro t ht
    simp only [quadraticEliminationSet, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | ⟨p, _, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact TestPoint.decidesPolys_negInf _
    · exact TestPoint.decidesPolys_exact _ _
    · exact TestPoint.decidesPolys_plusEps _ _
    · exact TestPoint.decidesPolys_exact _ _
    · exact TestPoint.decidesPolys_plusEps _ _
    · exact TestPoint.decidesPolys_exact _ _
    · exact TestPoint.decidesPolys_plusEps _ _
  · exact ⟨TestPoint.negInf, List.mem_cons_self, fun _ ↦ ⟨by simp, by simp⟩⟩
  · intro y p hp hne r hr
    have hdeg : (lastVarEquiv n p).natDegree ≤ 2 := hquad p hp
    let q := (lastVarEquiv n p).map (MvPolynomial.eval y)
    have hq_deg : q.natDegree ≤ 2 := Polynomial.natDegree_map_le.trans hdeg
    let aP := (lastVarEquiv n p).coeff 2
    let bP := (lastVarEquiv n p).coeff 1
    let cP := (lastVarEquiv n p).coeff 0
    let ΔP := bP ^ 2 - MvPolynomial.C 4 * aP * cP
    have ha : q.coeff 2 = MvPolynomial.eval y aP := by simp [q, aP]
    have hb : q.coeff 1 = MvPolynomial.eval y bP := by simp [q, bP]
    have hc : q.coeff 0 = MvPolynomial.eval y cP := by simp [q, cP]
    have hq_eq : q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · simp
      · have hgt : q.natDegree < k + 3 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hr_eval : MvPolynomial.eval y aP * r ^ 2 + MvPolynomial.eval y bP * r +
        MvPolynomial.eval y cP = 0 := by
      have h1 : q.eval r = 0 := by simpa [q, eval_map_lastVarEquiv] using hr
      rw [hq_eq] at h1
      simpa [ha, hb, hc] using h1
    have hp_list : p ∈ Φ.polys.toList := Finset.mem_toList.mpr hp
    by_cases ha0 : MvPolynomial.eval y aP = 0
    · -- Degenerate linear case `a(y) = 0`.
      have hb0 : MvPolynomial.eval y bP ≠ 0 := by
        intro hbz
        have hcz : MvPolynomial.eval y cP = 0 := by simpa [ha0, hbz] using hr_eval
        apply hne
        change q = 0
        rw [hq_eq, ha, hb, hc, ha0, hbz, hcz]
        simp
      have hr_val : -(MvPolynomial.eval y cP) / MvPolynomial.eval y bP = r := by
        field_simp [hb0]
        linarith [show MvPolynomial.eval y bP * r + MvPolynomial.eval y cP = 0 by
          simpa [ha0] using hr_eval]
      have hguard : (RealFormula.and (.atom aP .eq) (.atom bP .ne)).Holds y := ⟨ha0, hb0⟩
      constructor
      · refine ⟨TestPoint.exact (.and (.atom aP .eq) (.atom bP .ne))
          (fun z ↦ -(MvPolynomial.eval z cP) / MvPolynomial.eval z bP), ?_, by simpa using hguard,
          ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP]⟩)
        · simp [hr_val]
      · refine ⟨TestPoint.plusEps (.and (.atom aP .eq) (.atom bP .ne))
          (fun z ↦ -(MvPolynomial.eval z cP) / MvPolynomial.eval z bP), ?_, by simpa using hguard,
          ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP]⟩)
        · simp [hr_val]
    · -- Genuine quadratic case `a(y) ≠ 0`.
      have hΔ_eval : MvPolynomial.eval y ΔP =
          (MvPolynomial.eval y bP) ^ 2 - 4 * MvPolynomial.eval y aP * MvPolynomial.eval y cP := by
        simp [ΔP]
      have hsq : (2 * MvPolynomial.eval y aP * r + MvPolynomial.eval y bP) ^ 2 =
          MvPolynomial.eval y ΔP := by
        rw [hΔ_eval]
        linear_combination 4 * MvPolynomial.eval y aP * hr_eval
      have hΔ_nonneg : 0 ≤ MvPolynomial.eval y ΔP := by
        rw [← hsq]
        exact sq_nonneg _
      have hguard : (RealFormula.and (.atom aP .ne) (.atom ΔP .ge)).Holds y := ⟨ha0, hΔ_nonneg⟩
      have habs : 2 * MvPolynomial.eval y aP * r + MvPolynomial.eval y bP =
          Real.sqrt (MvPolynomial.eval y ΔP) ∨
          2 * MvPolynomial.eval y aP * r + MvPolynomial.eval y bP =
          -Real.sqrt (MvPolynomial.eval y ΔP) := by
        have hsqrt_sq : (Real.sqrt (MvPolynomial.eval y ΔP)) ^ 2 = MvPolynomial.eval y ΔP :=
          Real.sq_sqrt hΔ_nonneg
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hsqrt_sq.symm)
      rcases habs with hplus | hminus
      · have hr_val : (-(MvPolynomial.eval y bP) + Real.sqrt (MvPolynomial.eval y ΔP)) /
            (2 * MvPolynomial.eval y aP) = r := by
          field_simp [ha0]
          linarith
        constructor
        · refine ⟨TestPoint.exact (.and (.atom aP .ne) (.atom ΔP .ge))
            (fun z ↦ (-(MvPolynomial.eval z bP) + Real.sqrt (MvPolynomial.eval z ΔP)) /
              (2 * MvPolynomial.eval z aP)), ?_, by simpa using hguard, ?_⟩
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP, ΔP]⟩)
          · simp [hr_val]
        · refine ⟨TestPoint.plusEps (.and (.atom aP .ne) (.atom ΔP .ge))
            (fun z ↦ (-(MvPolynomial.eval z bP) + Real.sqrt (MvPolynomial.eval z ΔP)) /
              (2 * MvPolynomial.eval z aP)), ?_, by simpa using hguard, ?_⟩
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP, ΔP]⟩)
          · simp [hr_val]
      · have hr_val : (-(MvPolynomial.eval y bP) - Real.sqrt (MvPolynomial.eval y ΔP)) /
            (2 * MvPolynomial.eval y aP) = r := by
          field_simp [ha0]
          linarith
        constructor
        · refine ⟨TestPoint.exact (.and (.atom aP .ne) (.atom ΔP .ge))
            (fun z ↦ (-(MvPolynomial.eval z bP) - Real.sqrt (MvPolynomial.eval z ΔP)) /
              (2 * MvPolynomial.eval z aP)), ?_, by simpa using hguard, ?_⟩
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP, ΔP]⟩)
          · simp [hr_val]
        · refine ⟨TestPoint.plusEps (.and (.atom aP .ne) (.atom ΔP .ge))
            (fun z ↦ (-(MvPolynomial.eval z bP) - Real.sqrt (MvPolynomial.eval z ΔP)) /
              (2 * MvPolynomial.eval z aP)), ?_, by simpa using hguard, ?_⟩
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨p, hp_list, by simp [aP, bP, cP, ΔP]⟩)
          · simp [hr_val]

/-! ### Explicit constructive atomic VTS for linear test-points & non-vacuity witness -/

/-- Exact rational virtual substitution of `-b/a` into an atomic linear constraint
`c x + d ρ 0` (clearing the denominator by `a` with sign-preserving factor `a`, matching
`a * (d * a - c * b)` when `a ≠ 0`). -/
noncomputable def linearExactAtomVTS {n : ℕ} (a b : MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (ρ : RelOp) : RealFormula n :=
  let c := (lastVarEquiv n p).coeff 1
  let d := (lastVarEquiv n p).coeff 0
  .atom (a * (d * a - c * b)) ρ

/-- Constructive proof of Definition 1 (`defn:virtual-substitution`) for `linearExactAtomVTS`
on any polynomial `p` linear in `x_{n+1}`. -/
theorem isVirtualSubstitution_linearExactAtomVTS {n : ℕ} (a b : MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hlin : (lastVarEquiv n p).natDegree ≤ 1) (ρ : RelOp) :
    IsVirtualSubstitution (.atom p ρ)
      (TestPoint.exact (.atom a .ne) (fun y ↦ -(MvPolynomial.eval y b) / MvPolynomial.eval y a))
      (linearExactAtomVTS a b p ρ) := by
  rw [isVirtualSubstitution_exact_iff]
  intro y ha
  have ha0 : MvPolynomial.eval y a ≠ 0 := ha
  let q := (lastVarEquiv n p).map (MvPolynomial.eval y)
  have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    eq_C_mul_X_add_C_of_deg_le_one q (Polynomial.natDegree_map_le.trans hlin)
  have hev : MvPolynomial.eval (Fin.snoc y (-(MvPolynomial.eval y b) / MvPolynomial.eval y a)) p =
      (MvPolynomial.eval y ((lastVarEquiv n p).coeff 0) * MvPolynomial.eval y a -
        MvPolynomial.eval y ((lastVarEquiv n p).coeff 1) * MvPolynomial.eval y b) /
      MvPolynomial.eval y a := by
    rw [← eval_map_lastVarEquiv]
    change q.eval (-(MvPolynomial.eval y b) / MvPolynomial.eval y a) = _
    rw [hq_eq]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.coeff_map]
    field_simp [ha0]
    ring
  have hmul : MvPolynomial.eval y (a * ((lastVarEquiv n p).coeff 0 * a -
        (lastVarEquiv n p).coeff 1 * b)) =
      (MvPolynomial.eval y a) ^ 2 *
        MvPolynomial.eval (Fin.snoc y (-(MvPolynomial.eval y b) / MvPolynomial.eval y a)) p := by
    rw [hev]
    simp only [map_mul, map_sub]
    field_simp [ha0]
  have hsq_pos : 0 < (MvPolynomial.eval y a) ^ 2 := sq_pos_of_ne_zero ha0
  have hsign : SignType.sign (MvPolynomial.eval y (a * ((lastVarEquiv n p).coeff 0 * a -
        (lastVarEquiv n p).coeff 1 * b))) =
      SignType.sign (MvPolynomial.eval
        (Fin.snoc y (-(MvPolynomial.eval y b) / MvPolynomial.eval y a)) p) := by
    rw [hmul, sign_mul, sign_pos hsq_pos, one_mul]
  simpa [linearExactAtomVTS] using ρ.holds_iff_of_sign_eq hsign

/-- Non-degenerate joint-hypothesis witness for linear VTS (`defn:virtual-substitution` and
`eq:VTS`): for `Φ(y, x) := (y · x - 1 = 0 ∧ x > 0)`, `linearEliminationSet Φ` is complete,
`y = 2` is satisfied with witness `x = 1/2`, and `y = -2` is unsatisfiable. -/
theorem vts_linear_nonvacuity_witness :
    let p₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    let p₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let Φ : RealFormula 2 := .and (.atom p₁ .eq) (.atom p₂ .gt)
    Φ.IsLinearInLast ∧
    IsCompleteEliminationSet Φ (linearEliminationSet Φ) ∧
    (∃ x : ℝ, Φ.Holds (Fin.snoc (α := fun _ ↦ ℝ) ![2] x)) ∧
    ¬ (∃ x : ℝ, Φ.Holds (Fin.snoc (α := fun _ ↦ ℝ) ![-2] x)) := by
  intro p₁ p₂ Φ
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have hlin1 : (lastVarEquiv 1 p₁).natDegree ≤ 1 := by
    have h : lastVarEquiv 1 p₁ = Polynomial.C (MvPolynomial.X 0) * Polynomial.X - 1 := by
      dsimp only [p₁]
      rw [map_sub, map_mul, map_one, h0, h1, lastVarEquiv_X_castSucc, lastVarEquiv_X_last]
    rw [h]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hlin2 : (lastVarEquiv 1 p₂).natDegree ≤ 1 := by
    have h : lastVarEquiv 1 p₂ = Polynomial.X := by
      dsimp only [p₂]
      rw [h1, lastVarEquiv_X_last]
    rw [h]
    simp
  have hlin : Φ.IsLinearInLast := by
    intro p hp
    rcases (RealFormula.mem_polys_and _ _ _).mp hp with h | h
    · simp only [RealFormula.polys_atom, Finset.mem_singleton] at h
      exact h ▸ hlin1
    · simp only [RealFormula.polys_atom, Finset.mem_singleton] at h
      exact h ▸ hlin2
  refine ⟨hlin, isCompleteEliminationSet_linear Φ hlin, ?_, ?_⟩
  · refine ⟨(1 : ℝ) / 2, ?_⟩
    simp only [Φ, p₁, p₂, RealFormula.holds_and, RealFormula.holds_atom, RelOp.holds_eq,
      RelOp.holds_gt, map_sub, map_mul, map_one, MvPolynomial.eval_X]
    constructor <;> norm_num [Fin.snoc]
  · rintro ⟨x, h1', h2'⟩
    simp only [p₁, p₂, RealFormula.holds_atom, RelOp.holds_eq, RelOp.holds_gt, map_sub, map_mul,
      map_one, MvPolynomial.eval_X] at h1' h2'
    have h0' : Fin.snoc (α := fun _ ↦ ℝ) ![-2] x 0 = -2 := by simp [Fin.snoc]
    have h1'' : Fin.snoc (α := fun _ ↦ ℝ) ![-2] x 1 = x := by simp [Fin.snoc]
    rw [h0', h1''] at h1'
    rw [h1''] at h2'
    linarith

end Papers.arxiv_2302_06814
