module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00078.SAdicAndFixedPoints
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Cardinality of Forward Limit Sets and Concrete Substitution Semigroup Examples

Uncountability of forward limit sets for finitely generated prefix-free fixed-letter-free
substitution semigroups admitting two distinct fixed points with the same initial letter
(Section 8, `thmE`), together with the concrete examples and first-letter graph verifications
from Sections 1 and 2 of Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of semigroups of
substitutions* (`arXiv:2305.00078v1`):

- the Thue–Morse semigroup on two letters with two-element forward limit set (Figure `figA`);
- the Fibonacci and Sturmian substitution semigroups on two letters with uncountable forward
  limit sets (Figure `figB`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

/-! ### 1. Uncountability of Forward Limit Sets (Section 8) -/

section Cardinality
variable {A : Type*}

private lemma prefixComp_mem {S : Subsemigroup (Substitution A)} {f : ℕ → Substitution A}
    (hf : ∀ n, f n ∈ S) (n : ℕ) : prefixComp f n ∈ S := by
  induction n with
  | zero => exact hf 0
  | succ n ih => exact mul_mem ih (hf (n + 1))

private lemma prefixComp_const (f : Substitution A) (n : ℕ) :
    prefixComp (fun _ ↦ f) n = f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prefixComp_succ, ih, ← pow_succ]

private lemma pow_succ_mem {S : Subsemigroup (Substitution A)} {f : Substitution A} (hf : f ∈ S)
    (n : ℕ) : f ^ (n + 1) ∈ S := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ]; exact mul_mem ih hf

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  let φ : ℕ → ℕ := Nat.rec hS.nonempty.some fun _ prev ↦
    (hS.sdiff (Set.finite_Iic prev)).nonempty.some
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_not_ge ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).2, fun k ↦ ?_⟩
  cases k with
  | zero => exact hS.nonempty.some_mem
  | succ n => exact ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).1

private lemma infForwardLimitSetOf_subset_infForwardLimitSet (S : Subsemigroup (Substitution A))
    (B : Set A) : infForwardLimitSetOf S B ⊆ infForwardLimitSet S := by
  rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def]
  intro x hx
  rw [mem_infForwardLimitSetOf_iff_mem_closure] at hx ⊢
  refine closure_mono (fun v hv ↦ ?_) hx
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, _, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, hs, a, mem_univ a, rfl⟩

/-- Every element of `sigmaSet S a` belongs to `forwardLimitSet S`. -/
theorem sigmaSet_subset_forwardLimitSet (S : Subsemigroup (Substitution A)) (a : A) :
    sigmaSet S a ⊆ forwardLimitSet S := by
  rintro _ ⟨x, rfl, -, g, hg, hlim⟩
  rw [infinite_mem_forwardLimitSet]
  apply infForwardLimitSetOf_subset_infForwardLimitSet S {a}
  exact mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
    ⟨prefixComp g, prefixComp_mem hg, hlim⟩

private lemma infinite_mem_sigmaSet_of_fixedPoint {S : Subsemigroup (Substitution A)}
    (hflf : IsFixedLetterFreeSemigroup S) {a : A} {x : ℕ → A}
    (hx : x ∈ semigroupInfFixedPoints S) (hx0 : x 0 = a) :
    WordExt.infinite x ∈ sigmaSet S a := by
  rcases mem_semigroupInfFixedPoints.mp hx with ⟨f, hfS, hfx⟩
  refine mem_sigmaSet.mpr ⟨x, rfl, hx0, fun _ ↦ f, fun _ ↦ hfS, ?_⟩
  simpa only [prefixComp_const] using (tendsto_add_atTop_iff_nat 1).mpr
    (f.tendsto_pow_ofLetter_fixedPoint (isFixedLetterFreeSemigroup_iff.mp hflf f hfS) hx0 hfx)

private lemma actExt_mem_sigmaSet {S : Subsemigroup (Substitution A)} {a : A}
    {h : Substitution A} (hhS : h ∈ S) (hha : h.firstLetter a = a) {u : WordExt A}
    (hu : u ∈ sigmaSet S a) : h.actExt u ∈ sigmaSet S a := by
  rcases mem_sigmaSet.mp hu with ⟨y, rfl, hy0, g, hg, hlim⟩
  let g' : ℕ → Substitution A := fun n ↦ match n with | 0 => h | m + 1 => g m
  have hg'_mem : ∀ n, g' n ∈ S := fun n ↦ by cases n with | zero => exact hhS | succ m => exact hg m
  have hg'_succ : ∀ n, prefixComp g' (n + 1) = h * prefixComp g n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixComp_succ, ih, prefixComp_succ, mul_assoc]
  refine mem_sigmaSet.mpr ⟨h.actInf y, rfl, by rw [h.actInf_zero, hy0, hha], g', hg'_mem, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((h.continuous_actExt.tendsto (.infinite y)).comp hlim).congr'
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]; rw [hg'_succ n, Substitution.actExt_mul]

private lemma pow_actExt_mem_sigmaSet {S : Subsemigroup (Substitution A)} {a : A}
    {h : Substitution A} (hhS : h ∈ S) (hha : h.firstLetter a = a) {u : WordExt A}
    (hu : u ∈ sigmaSet S a) (n : ℕ) : (h ^ n).actExt u ∈ sigmaSet S a := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [pow_succ', Substitution.actExt_mul]; exact actExt_mem_sigmaSet hhS hha ih

private lemma injective_actInf_of_mem_closure {F : Set (Substitution A)}
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) {g : Substitution A}
    (hg : g ∈ Subsemigroup.closure F) : Injective g.actInf :=
  Subsemigroup.closure_induction
    (fun f hf ↦ f.injective_actInf_of_prefixFree (hpref f hf))
    (fun f₁ f₂ _ _ ih₁ ih₂ ↦ by
      have heq : (f₁ * f₂).actInf = f₁.actInf ∘ f₂.actInf := funext (f₁.actInf_mul f₂)
      rw [heq]; exact ih₁.comp ih₂)
    hg

private lemma firstLetter_eq_of_dist_lt_one {u v : WordExt A} (h : dist u v < 1) :
    u.firstLetter = v.firstLetter := by
  rcases eq_or_ne u v with rfl | hne
  · rfl
  · by_contra hfirst
    have hc0 : u.coord 0 ≠ v.coord 0 := by
      simp only [Combinatorics.WordExt.coord_zero_eq_some_firstLetter]
      exact (Option.some_injective A).ne hfirst
    have hfd : PiNat.firstDiff u.coord v.coord = 0 := by
      by_contra hpos; exact hc0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
    rw [WordExt.dist_eq_of_ne hne, hfd] at h; norm_num at h

private lemma uncountable_infForwardLimitSet_of_uncountable {S : Subsemigroup (Substitution A)}
    (h : Uncountable (forwardLimitSet S)) : Uncountable (infForwardLimitSet S) := by
  let f : infForwardLimitSet S → forwardLimitSet S := fun x ↦
    ⟨.infinite x.1, infinite_mem_forwardLimitSet.mpr x.2⟩
  have hsurj : Surjective f := by
    rintro ⟨u, hu⟩
    rcases forwardLimitSetOf_subset_range_infinite S univ
      (by rwa [← forwardLimitSet_def]) with ⟨x, rfl⟩
    exact ⟨⟨x, infinite_mem_forwardLimitSet.mp hu⟩, rfl⟩
  exact hsurj.uncountable

private lemma preperfect_sigmaSet [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) {a : A}
    {w₁ w₂ : ℕ → A} (hw₁ : w₁ ∈ semigroupInfFixedPoints (Subsemigroup.closure F))
    (hw₂ : w₂ ∈ semigroupInfFixedPoints (Subsemigroup.closure F))
    (hw₁0 : w₁ 0 = a) (hw₂0 : w₂ 0 = a) (hne : w₁ ≠ w₂) :
    Preperfect (sigmaSet (Subsemigroup.closure F) a) := by
  let S := Subsemigroup.closure F
  rw [preperfect_iff_nhds]; intro u hu U hU
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  rcases mem_sigmaSet.mp hu with ⟨x, rfl, hx0, g, hg, hlim⟩
  obtain ⟨y, hy_mem, hyx⟩ : ∃ y : ℕ → A, WordExt.infinite y ∈ sigmaSet S a ∧ y ≠ x := by
    by_cases hx1 : x = w₁
    · exact ⟨w₂, infinite_mem_sigmaSet_of_fixedPoint hflf hw₂ hw₂0,
        fun h ↦ hne (hx1.symm.trans h.symm)⟩
    · exact ⟨w₁, infinite_mem_sigmaSet_of_fixedPoint hflf hw₁ hw₁0, Ne.symm hx1⟩
  have hy0 : y 0 = a := by
    rcases mem_sigmaSet.mp hy_mem with ⟨y', hy_eq, hy0', -⟩
    exact Combinatorics.WordExt.infinite.inj hy_eq ▸ hy0'
  have hdist_xy_pos : 0 < dist (WordExt.infinite x) (WordExt.infinite y) :=
    dist_pos.mpr fun h ↦ hyx (Combinatorics.WordExt.infinite.inj h.symm)
  let ε : ℝ := min (ε₀ / 2) (min (dist (WordExt.infinite x) (WordExt.infinite y)) 1)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (lt_min hdist_xy_pos zero_lt_one)
  have hx_cl : WordExt.infinite x ∈ closure (semigroupFixedPoints S) :=
    mem_closure_semigroupFixedPoints_of_subseq_tendsto hFfin hflf hg strictMono_id hx0 hlim
  obtain ⟨zExt, hz_fix, hdist_xz⟩ := Metric.mem_closure_iff.mp hx_cl ε hε_pos
  rw [hflf.semigroupFixedPoints_eq_image] at hz_fix
  rcases hz_fix with ⟨z, hz_inf, rfl⟩
  rcases mem_semigroupInfFixedPoints.mp hz_inf with ⟨h, hhS, hhz⟩
  have hz0 : z 0 = a := by
    have hlt1 : dist (WordExt.infinite x) (WordExt.infinite z) < 1 :=
      hdist_xz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa [hx0] using (firstLetter_eq_of_dist_lt_one hlt1).symm
  have hha : h.firstLetter a = a := by rw [← hz0, ← h.actInf_zero, hhz]
  have hzy : z ≠ y := fun hEq ↦ by
    subst hEq
    exact lt_irrefl _ (hdist_xz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_pow := h.tendsto_pow_ofLetter_fixedPoint
    (isFixedLetterFreeSemigroup_iff.mp hflf h hhS) hz0 hhz
  have hh_len : Tendsto (fun n : ℕ ↦ ((h ^ n) (.of a)).length) atTop atTop :=
    WordExt.tendsto_length_atTop_of_tendsto_infinite
      (by simpa only [Substitution.actExt_ofLetter] using hh_pow)
  have hy_lim : Tendsto (fun n ↦ (h ^ n).actExt (.infinite y)) atTop (𝓝 (.infinite z)) :=
    tendsto_actExt_of_firstLetter_eq (fun _ ↦ by simp [hy0]) hh_pow (by simpa using hh_len)
  rcases eq_or_ne z x with rfl | hzx
  · obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hy_lim ε₀ hε₀_pos).exists
    have hinj_pow : Injective (h ^ n).actInf := by
      have hinj_h := injective_actInf_of_mem_closure hpref hhS
      clear hn
      induction n with
      | zero => intro _ _ h0; simpa using h0
      | succ m ih =>
        have hmul : (h ^ (m + 1)).actInf = h.actInf ∘ (h ^ m).actInf := by
          rw [pow_succ']; exact funext (h.actInf_mul (h ^ m))
        rw [hmul]; exact hinj_h.comp ih
    have hz_pow : (h ^ n).actInf z = z := by
      clear hn hinj_pow
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', Substitution.actInf_mul, ih, hhz]
    refine ⟨(h ^ n).actExt (.infinite y),
      ⟨hball (Metric.mem_ball.mpr hn), pow_actExt_mem_sigmaSet hhS hha hy_mem n⟩, ?_⟩
    intro heq
    simp only [Combinatorics.Substitution.actExt_infinite,
      Combinatorics.WordExt.infinite.injEq] at heq
    exact hzy (hinj_pow (heq.trans hz_pow.symm)).symm
  · have hdist_zx_pos : 0 < dist (WordExt.infinite x) (WordExt.infinite z) :=
      dist_pos.mpr fun h ↦ hzx (Combinatorics.WordExt.infinite.inj h.symm)
    let δ : ℝ := min (ε₀ / 2) (dist (WordExt.infinite x) (WordExt.infinite z))
    obtain ⟨n, hn⟩ :=
      (Metric.tendsto_nhds.mp hy_lim δ (lt_min (half_pos hε₀_pos) hdist_zx_pos)).exists
    refine ⟨(h ^ n).actExt (.infinite y), ⟨hball ?_, pow_actExt_mem_sigmaSet hhS hha hy_mem n⟩, ?_⟩
    · rw [Metric.mem_ball]
      have hd1 : dist ((h ^ n).actExt (.infinite y)) (.infinite z) < ε₀ / 2 :=
        hn.trans_le (min_le_left _ _)
      have hd2 : dist (WordExt.infinite z) (WordExt.infinite x) < ε₀ / 2 := by
        rw [dist_comm]; exact hdist_xz.trans_le (min_le_left _ _)
      exact (dist_triangle _ (WordExt.infinite z) _).trans_lt
        ((add_lt_add hd1 hd2).trans_eq (add_halves ε₀))
    · intro heq; rw [heq] at hn; exact lt_irrefl _ (hn.trans_le (min_le_right _ _))

/-- Over a finite alphabet `A`, if `F` is a finite prefix-free generating set of a
fixed-letter-free substitution semigroup `S = Subsemigroup.closure F` and `semigroupFixedPoints S`
contains two distinct words sharing the same first letter, then `forwardLimitSet S` is
uncountable. -/
theorem uncountable_forwardLimitSet [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    (hfix : ∃ u v : WordExt A,
      u ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        v ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        u ≠ v ∧ u.firstLetter = v.firstLetter)
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) :
    Uncountable (forwardLimitSet (Subsemigroup.closure F)) := by
  let S := Subsemigroup.closure F
  rcases hfix with ⟨u, v, hu, hv, huv, hfirst⟩
  rw [hflf.semigroupFixedPoints_eq_image] at hu hv
  rcases hu with ⟨w₁, hw₁, rfl⟩
  rcases hv with ⟨w₂, hw₂, rfl⟩
  have hne : w₁ ≠ w₂ := fun h ↦ huv (congrArg WordExt.infinite h)
  let a : A := w₁ 0
  have hw₂0 : w₂ 0 = a := by simpa [a] using hfirst.symm
  have hperf : Perfect (closure (sigmaSet S a)) :=
    (preperfect_sigmaSet hFfin hflf hpref hw₁ hw₂ rfl hw₂0 hne).perfect_closure
  have hne_cl : (closure (sigmaSet S a)).Nonempty :=
    ⟨.infinite w₁, subset_closure (infinite_mem_sigmaSet_of_fixedPoint hflf hw₁ rfl)⟩
  have hsub : closure (sigmaSet S a) ⊆ forwardLimitSet S := by
    rw [forwardLimitSet_def]
    exact (isClosed_forwardLimitSetOf S univ).closure_subset_iff.mpr
      (by rw [← forwardLimitSet_def]; exact sigmaSet_subset_forwardLimitSet S a)
  have hcard : Cardinal.continuum ≤ Cardinal.mk (forwardLimitSet S) :=
    (hperf.continuum_le_mk hne_cl).trans (Cardinal.mk_le_mk_of_subset hsub)
  rw [← not_countable_iff]; intro hcnt
  exact not_lt_of_ge hcard (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

/-- Infinite-word formulation of `uncountable_forwardLimitSet`: under the same hypotheses,
`infForwardLimitSet (Subsemigroup.closure F)` is uncountable. -/
theorem uncountable_infForwardLimitSet [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    (hfix : ∃ u v : WordExt A,
      u ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        v ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        u ≠ v ∧ u.firstLetter = v.firstLetter)
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) :
    Uncountable (infForwardLimitSet (Subsemigroup.closure F)) :=
  uncountable_infForwardLimitSet_of_uncountable (uncountable_forwardLimitSet hFfin hflf hfix hpref)

/-- Set-countability negation form of `uncountable_forwardLimitSet`. -/
theorem not_countable_forwardLimitSet [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    (hfix : ∃ u v : WordExt A,
      u ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        v ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        u ≠ v ∧ u.firstLetter = v.firstLetter)
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) :
    ¬ (forwardLimitSet (Subsemigroup.closure F)).Countable := by
  have _ := uncountable_forwardLimitSet hFfin hflf hfix hpref
  exact fun h ↦ not_countable h.to_subtype

/-- Set-countability negation form of `uncountable_infForwardLimitSet`. -/
theorem not_countable_infForwardLimitSet [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    (hfix : ∃ u v : WordExt A,
      u ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        v ∈ semigroupFixedPoints (Subsemigroup.closure F) ∧
        u ≠ v ∧ u.firstLetter = v.firstLetter)
    (hpref : ∀ f ∈ F, f.IsPrefixFreeOnLetters) :
    ¬ (infForwardLimitSet (Subsemigroup.closure F)).Countable := by
  have _ := uncountable_infForwardLimitSet hFfin hflf hfix hpref
  exact fun h ↦ not_countable h.to_subtype

end Cardinality

/-! ### 2. Concrete Fibonacci and Sturmian Substitution Examples -/

section SturmianExamples

private lemma forwardLimitSet_mono {A : Type*} {S₁ S₂ : Subsemigroup (Substitution A)}
    (h : S₁ ≤ S₂) : forwardLimitSet S₁ ⊆ forwardLimitSet S₂ := by
  rw [forwardLimitSet_def, forwardLimitSet_def, forwardLimitSetOf_eq_closure_inter_range_infinite,
    forwardLimitSetOf_eq_closure_inter_range_infinite]
  refine inter_subset_inter_left _ (closure_mono fun v hv ↦ ?_)
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, ha, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, h hs, a, ha, rfl⟩

/-- The Fibonacci substitution `f` on `Bool` (`false ↦ [false, true]`, `true ↦ [false]`). -/
@[expose] def sturmianF : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false else .of false * .of true
theorem sturmianF_def :
    sturmianF =
      Substitution.ofLetterMap fun b ↦ if b then .of false else .of false * .of true := rfl
@[simp, grind =] theorem sturmianF_apply_of_false :
    sturmianF (.of false) = .of false * .of true := rfl
@[simp, grind =] theorem sturmianF_apply_of_true : sturmianF (.of true) = .of false := rfl

/-- Second Fibonacci/Sturmian generator `g` on `Bool` (`false ↦ [true, false]`,
`true ↦ [false]`). -/
@[expose] def sturmianG : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false else .of true * .of false
theorem sturmianG_def :
    sturmianG =
      Substitution.ofLetterMap fun b ↦ if b then .of false else .of true * .of false := rfl
@[simp, grind =] theorem sturmianG_apply_of_false :
    sturmianG (.of false) = .of true * .of false := rfl
@[simp, grind =] theorem sturmianG_apply_of_true : sturmianG (.of true) = .of false := rfl

/-- Letter-exchange Sturmian generator `h` on `Bool` (`false ↦ [true]`, `true ↦ [false]`). -/
@[expose] def sturmianH : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false else .of true
theorem sturmianH_def :
    sturmianH = Substitution.ofLetterMap fun b ↦ if b then .of false else .of true := rfl
@[simp, grind =] theorem sturmianH_apply_of_false : sturmianH (.of false) = .of true := rfl
@[simp, grind =] theorem sturmianH_apply_of_true : sturmianH (.of true) = .of false := rfl

/-- Composite Sturmian substitution `k = sturmianF * sturmianG` (`false ↦ [false, false, true]`,
`true ↦ [false, true]`), which restores prefix-freeness alongside `sturmianG`. -/
@[expose] def sturmianK : Substitution Bool := sturmianF * sturmianG
theorem sturmianK_def : sturmianK = sturmianF * sturmianG := rfl
@[simp, grind =] theorem sturmianK_apply_of_false :
    sturmianK (.of false) = .of false * (.of false * .of true) := by simp [sturmianK_def]
@[simp, grind =] theorem sturmianK_apply_of_true :
    sturmianK (.of true) = .of false * .of true := by simp [sturmianK_def]

/-- First-letter graph edges for the Sturmian triple `{sturmianF, sturmianG, sturmianH}` on
`Bool` (`false = a`, `true = b`). -/
theorem firstLetter_sturmian_figB :
    sturmianF.firstLetter false = false ∧ sturmianF.firstLetter true = false ∧
    sturmianG.firstLetter false = true ∧ sturmianG.firstLetter true = false ∧
    sturmianH.firstLetter false = true ∧ sturmianH.firstLetter true = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The Fibonacci substitution `sturmianF` is not prefix-free on distinct letters, since
`sturmianF (.of true) = [false]` is a prefix of `sturmianF (.of false) = [false, true]`. -/
theorem not_isPrefixFreeOnLetters_sturmianF : ¬ sturmianF.IsPrefixFreeOnLetters := by
  simp only [Combinatorics.Substitution.isPrefixFreeOnLetters_iff]; intro h
  exact h true false (by decide) (by simp [Combinatorics.isWordPrefix_iff])

/-- The substitution semigroup generated by `{sturmianG, sturmianK}` is fixed-letter-free. -/
theorem isFixedLetterFreeSemigroup_closure_sturmianGK :
    IsFixedLetterFreeSemigroup (Subsemigroup.closure {sturmianG, sturmianK}) := by
  have hinv : ∀ s ∈ Subsemigroup.closure ({sturmianG, sturmianK} : Set (Substitution Bool)),
      2 ≤ (s (.of false)).length ∧ (s = sturmianG ∨ 2 ≤ (s (.of true)).length) := fun s hs ↦
    Subsemigroup.closure_induction
      (fun f hf ↦ by
        rcases hf with rfl | rfl
        · exact ⟨by simp [FreeSemigroup.length_mul], Or.inl rfl⟩
        · exact ⟨by simp [FreeSemigroup.length_mul], Or.inr (by simp [FreeSemigroup.length_mul])⟩)
      (fun s₁ s₂ _ _ ih₁ ih₂ ↦ by
        refine ⟨ih₂.1.trans (s₁.length_le_length_apply _), Or.inr ?_⟩
        rcases ih₂.2 with rfl | hlen2
        · simpa [Combinatorics.Substitution.mul_apply] using ih₁.1
        · exact hlen2.trans (s₁.length_le_length_apply _))
      hs
  rw [isFixedLetterFreeSemigroup_iff]; intro s hs
  simp only [Combinatorics.Substitution.isFixedLetterFree_iff]; intro b
  obtain ⟨hf_len, ht_cases⟩ := hinv s hs
  cases b with
  | false =>
    intro heq
    have := congrArg FreeSemigroup.length heq
    simp only [FreeSemigroup.length_of] at this; omega
  | true =>
    rcases ht_cases with rfl | ht_len
    · intro heq; have := congrArg FreeSemigroup.head heq; simp at this
    · intro heq
      have := congrArg FreeSemigroup.length heq
      simp only [FreeSemigroup.length_of] at this; omega

private lemma isPrefixFreeOnLetters_sturmianGK :
    ∀ f ∈ ({sturmianG, sturmianK} : Set (Substitution Bool)), f.IsPrefixFreeOnLetters := by
  rintro f (rfl | rfl) <;>
    · simp only [Combinatorics.Substitution.isPrefixFreeOnLetters_iff]
      intro a b hab; cases a <;> cases b <;> simp at hab ⊢

private lemma coord_one_of_fixed_actInf_false {s : Substitution Bool} {x : ℕ → Bool}
    (hx0 : x 0 = false) (hxs : s.actInf x = x) {c : Bool}
    (hc : (wordToList (s (.of false)))[1]? = some c) : x 1 = c := by
  have hprep : x = PiNat.prependWord [false] fun k ↦ x (1 + k) :=
    (PiNat.prependWord_eq_self (w := [false]) (y := x) fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hx0).symm
  have hact : x = PiNat.prependWord (wordToList (s (.of false))) (s.actInf fun k ↦ x (1 + k)) :=
    calc x = s.actInf x := hxs.symm
      _ = s.actInf (PiNat.prependWord [false] fun k ↦ x (1 + k)) := congrArg s.actInf hprep
      _ = _ := s.actInf_prependWord_of false _
  have hlt : 1 < (wordToList (s (.of false))).length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc; simp at hc
  have h1 := congrFun hact 1
  rw [PiNat.prependWord_apply_of_lt hlt] at h1
  rw [List.getElem?_eq_getElem hlt] at hc
  exact h1.trans (Option.some.inj hc)

/-- Joint intended-domain non-vacuity and uncountability for `{sturmianG, sturmianK}`: every
hypothesis of `uncountable_forwardLimitSet` holds on `{sturmianG, sturmianK}`, so its forward
limit set is uncountable. -/
theorem uncountable_forwardLimitSet_sturmianGK :
    Uncountable (forwardLimitSet (Subsemigroup.closure {sturmianG, sturmianK})) := by
  let F₀ : Set (Substitution Bool) := {sturmianG, sturmianK}
  let S₀ := Subsemigroup.closure F₀
  have hfin : F₀.Finite := (finite_singleton sturmianK).insert sturmianG
  have hflf := isFixedLetterFreeSemigroup_closure_sturmianGK
  have hs₁_mem : sturmianK ∈ S₀ := Subsemigroup.subset_closure (Or.inr rfl)
  have hs₂_mem : sturmianG * sturmianG ∈ S₀ :=
    mul_mem (Subsemigroup.subset_closure (Or.inl rfl)) (Subsemigroup.subset_closure (Or.inl rfl))
  obtain ⟨x₁, ⟨hx₁0, hx₁fix⟩, -⟩ :=
    sturmianK.existsUnique_fixed_actInf (a := false)
      (isFixedLetterFreeSemigroup_iff.mp hflf _ hs₁_mem)
      (by simp [Combinatorics.Substitution.firstLetter_def])
  obtain ⟨x₂, ⟨hx₂0, hx₂fix⟩, -⟩ :=
    (sturmianG * sturmianG).existsUnique_fixed_actInf (a := false)
      (isFixedLetterFreeSemigroup_iff.mp hflf _ hs₂_mem)
      (by simp [Combinatorics.Substitution.firstLetter_def])
  have hx₁_1 : x₁ 1 = false := coord_one_of_fixed_actInf_false hx₁0 hx₁fix (by simp)
  have hx₂_1 : x₂ 1 = true := coord_one_of_fixed_actInf_false hx₂0 hx₂fix (by simp)
  have hne : WordExt.infinite x₁ ≠ WordExt.infinite x₂ := fun h ↦ by
    have h1 := congrFun (Combinatorics.WordExt.infinite.inj h) 1
    rw [hx₁_1, hx₂_1] at h1; exact Bool.false_ne_true h1
  refine uncountable_forwardLimitSet hfin hflf ⟨.infinite x₁, .infinite x₂, ?_, ?_, hne, ?_⟩
    isPrefixFreeOnLetters_sturmianGK
  · exact mem_semigroupFixedPoints.mpr ⟨sturmianK, hs₁_mem, by simp [hx₁fix]⟩
  · exact mem_semigroupFixedPoints.mpr ⟨sturmianG * sturmianG, hs₂_mem, by simp [hx₂fix]⟩
  · simp [hx₁0, hx₂0]

/-- The forward limit set of the Fibonacci pair `{sturmianF, sturmianG}` is uncountable, even
though `sturmianF` fails prefix-freeness on letters. -/
theorem uncountable_forwardLimitSet_sturmianFG :
    Uncountable (forwardLimitSet (Subsemigroup.closure {sturmianF, sturmianG})) := by
  have _ := uncountable_forwardLimitSet_sturmianGK
  have hle : Subsemigroup.closure ({sturmianG, sturmianK} : Set (Substitution Bool)) ≤
      Subsemigroup.closure {sturmianF, sturmianG} := by
    rw [Subsemigroup.closure_le]; rintro s (rfl | rfl)
    · exact Subsemigroup.subset_closure (Or.inr rfl)
    · rw [sturmianK_def]
      exact mul_mem (Subsemigroup.subset_closure (Or.inl rfl))
        (Subsemigroup.subset_closure (Or.inr rfl))
  exact (inclusion_injective (forwardLimitSet_mono hle)).uncountable

/-- The forward limit set of the semigroup of all Sturmian substitutions, generated by
`{sturmianF, sturmianG, sturmianH}`, is uncountable. -/
theorem uncountable_sturmian_forwardLimitSet :
    Uncountable (forwardLimitSet (Subsemigroup.closure {sturmianF, sturmianG, sturmianH})) := by
  have _ := uncountable_forwardLimitSet_sturmianFG
  have hle : Subsemigroup.closure ({sturmianF, sturmianG} : Set (Substitution Bool)) ≤
      Subsemigroup.closure {sturmianF, sturmianG, sturmianH} :=
    Subsemigroup.closure_mono fun s hs ↦ by
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  exact (inclusion_injective (forwardLimitSet_mono hle)).uncountable

/-- Infinite-word formulation of `uncountable_sturmian_forwardLimitSet`. -/
theorem uncountable_sturmian_infForwardLimitSet :
    Uncountable (infForwardLimitSet (Subsemigroup.closure {sturmianF, sturmianG, sturmianH})) :=
  uncountable_infForwardLimitSet_of_uncountable uncountable_sturmian_forwardLimitSet

end SturmianExamples

/-! ### 3. Thue–Morse Substitution Semigroup Example -/

section ThueMorseExample

/-- The Thue–Morse substitution `f` on `Bool` (`false ↦ [false, true]`,
`true ↦ [true, false]`). -/
@[expose] def thueMorseF : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of true * .of false else .of false * .of true
theorem thueMorseF_def :
    thueMorseF =
      Substitution.ofLetterMap fun b ↦
        if b then .of true * .of false else .of false * .of true := rfl
@[simp, grind =] theorem thueMorseF_apply_of_false :
    thueMorseF (.of false) = .of false * .of true := rfl
@[simp, grind =] theorem thueMorseF_apply_of_true :
    thueMorseF (.of true) = .of true * .of false := rfl

/-- Complementary Thue–Morse substitution `g` on `Bool` (`false ↦ [true, false]`,
`true ↦ [false, true]`). -/
@[expose] def thueMorseG : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false * .of true else .of true * .of false
theorem thueMorseG_def :
    thueMorseG =
      Substitution.ofLetterMap fun b ↦
        if b then .of false * .of true else .of true * .of false := rfl
@[simp, grind =] theorem thueMorseG_apply_of_false :
    thueMorseG (.of false) = .of true * .of false := rfl
@[simp, grind =] theorem thueMorseG_apply_of_true :
    thueMorseG (.of true) = .of false * .of true := rfl

/-- Letter-swap involution `h` on `Bool` (`false ↦ [true]`, `true ↦ [false]`). -/
@[expose] def thueMorseH : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false else .of true
theorem thueMorseH_def :
    thueMorseH = Substitution.ofLetterMap fun b ↦ if b then .of false else .of true := rfl
@[simp, grind =] theorem thueMorseH_apply_of_false : thueMorseH (.of false) = .of true := rfl
@[simp, grind =] theorem thueMorseH_apply_of_true : thueMorseH (.of true) = .of false := rfl

/-- Factorization and commutation relation `g = h * f = f * h` for the Thue–Morse generators. -/
theorem thueMorseG_eq_mul :
    thueMorseG = thueMorseH * thueMorseF ∧ thueMorseG = thueMorseF * thueMorseH :=
  ⟨Substitution.hom_ext fun b ↦ by cases b <;> rfl,
   Substitution.hom_ext fun b ↦ by cases b <;> rfl⟩

/-- First-letter graph edges for the Thue–Morse pair `{thueMorseF, thueMorseG}` on `Bool`
(`false = a`, `true = b`). -/
theorem firstLetter_thueMorse_figA :
    thueMorseF.firstLetter false = false ∧ thueMorseF.firstLetter true = true ∧
    thueMorseG.firstLetter false = true ∧ thueMorseG.firstLetter true = false :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma thueMorseH_mul_self : thueMorseH * thueMorseH = 1 :=
  Substitution.hom_ext fun b ↦ by cases b <;> rfl

private lemma thueMorseH_comm_thueMorseF : thueMorseH * thueMorseF = thueMorseF * thueMorseH :=
  thueMorseG_eq_mul.1.symm.trans thueMorseG_eq_mul.2

private lemma thueMorseH_comm_pow (n : ℕ) :
    thueMorseH * thueMorseF ^ n = thueMorseF ^ n * thueMorseH := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, thueMorseH_comm_thueMorseF, ← mul_assoc]

private lemma mem_closure_thueMorse_normal_form {s : Substitution Bool}
    (hs : s ∈ Subsemigroup.closure ({thueMorseF, thueMorseG} : Set (Substitution Bool))) :
    ∃ n : ℕ, s = thueMorseF ^ (n + 1) ∨ s = thueMorseH * thueMorseF ^ (n + 1) := by
  refine Subsemigroup.closure_induction (fun f hf ↦ ?_) (fun s₁ s₂ _ _ ih₁ ih₂ ↦ ?_) hs
  · rcases hf with rfl | rfl
    · exact ⟨0, Or.inl (by simp)⟩
    · exact ⟨0, Or.inr (by simp [thueMorseG_eq_mul.1])⟩
  · rcases ih₁ with ⟨n₁, rfl | rfl⟩ <;> rcases ih₂ with ⟨n₂, rfl | rfl⟩
    · refine ⟨n₁ + n₂ + 1, Or.inl ?_⟩
      rw [← pow_add, show n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 1 + 1 by omega]
    · refine ⟨n₁ + n₂ + 1, Or.inr ?_⟩
      rw [← mul_assoc, ← thueMorseH_comm_pow (n₁ + 1), mul_assoc, ← pow_add,
        show n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 1 + 1 by omega]
    · refine ⟨n₁ + n₂ + 1, Or.inr ?_⟩
      rw [mul_assoc, ← pow_add, show n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 1 + 1 by omega]
    · refine ⟨n₁ + n₂ + 1, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc (thueMorseF ^ (n₁ + 1)), ← thueMorseH_comm_pow (n₁ + 1),
        mul_assoc thueMorseH (thueMorseF ^ (n₁ + 1)), ← mul_assoc thueMorseH thueMorseH,
        thueMorseH_mul_self, one_mul, ← pow_add,
        show n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 1 + 1 by omega]

private lemma closure_range_subset_insert_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {L : X} (hlim : Tendsto u atTop (𝓝 L)) :
    closure (range u) ⊆ insert L (range u) := by
  intro v hv
  by_cases hvL : v = L
  · exact Or.inl hvL
  · by_cases hv_mem : v ∈ range u
    · exact Or.inr hv_mem
    · exfalso
      obtain ⟨U, V, hU, hV, hvU, hLV, hdisj⟩ := t2_separation hvL
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (hV.mem_nhds hLV))
      have hW_open : IsOpen (U ∩ (u '' Set.Iio N)ᶜ) :=
        hU.inter ((Set.finite_Iio N).image u).isClosed.isOpen_compl
      have hvW : v ∈ U ∩ (u '' Set.Iio N)ᶜ := ⟨hvU, fun ⟨k, _, hk⟩ ↦ hv_mem ⟨k, hk⟩⟩
      obtain ⟨_, ⟨hnU, hnNot⟩, n, rfl⟩ := mem_closure_iff.mp hv _ hW_open hvW
      exact hdisj.le_bot ⟨hnU, hN n (Nat.le_of_not_lt fun hlt ↦ hnNot ⟨n, hlt, rfl⟩)⟩

/-- The forward limit set of the Thue–Morse substitution semigroup generated by
`{thueMorseF, thueMorseG}` consists of precisely the two distinct fixed points `x₀` (starting
with `false`) and `thueMorseH.actInf x₀` (starting with `true`) of `thueMorseF`. -/
theorem forwardLimitSet_closure_thueMorse_eq :
    ∃ x₀ : ℕ → Bool, x₀ 0 = false ∧ thueMorseF.actInf x₀ = x₀ ∧
      x₀ ≠ thueMorseH.actInf x₀ ∧
      thueMorseF.actInf (thueMorseH.actInf x₀) = thueMorseH.actInf x₀ ∧
      (∀ y : ℕ → Bool, thueMorseF.actInf y = y → y = x₀ ∨ y = thueMorseH.actInf x₀) ∧
      forwardLimitSet (Subsemigroup.closure {thueMorseF, thueMorseG}) =
        {.infinite x₀, .infinite (thueMorseH.actInf x₀)} := by
  let S := Subsemigroup.closure ({thueMorseF, thueMorseG} : Set (Substitution Bool))
  have hflfF : thueMorseF.IsFixedLetterFree := by
    simp only [Combinatorics.Substitution.isFixedLetterFree_iff]; intro b
    cases b <;> intro heq <;> have := congrArg FreeSemigroup.length heq <;>
      simp [FreeSemigroup.length_mul] at this
  obtain ⟨x₀, ⟨hx₀0, hx₀fix⟩, hx₀uniq⟩ :=
    thueMorseF.existsUnique_fixed_actInf (a := false) hflfF
      (by simp [Combinatorics.Substitution.firstLetter_def])
  obtain ⟨x₁, ⟨_, _⟩, hx₁uniq⟩ :=
    thueMorseF.existsUnique_fixed_actInf (a := true) hflfF
      (by simp [Combinatorics.Substitution.firstLetter_def])
  have hHx₀0 : thueMorseH.actInf x₀ 0 = true := by
    rw [Substitution.actInf_zero, hx₀0]; rfl
  have hx₀_ne : x₀ ≠ thueMorseH.actInf x₀ := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [hx₀0, hHx₀0] at h0
    exact Bool.false_ne_true h0
  have hHx₀fix : thueMorseF.actInf (thueMorseH.actInf x₀) = thueMorseH.actInf x₀ := by
    rw [← Substitution.actInf_mul, ← thueMorseH_comm_thueMorseF, Substitution.actInf_mul, hx₀fix]
  have hHx₀_eq_x₁ : thueMorseH.actInf x₀ = x₁ := hx₁uniq _ ⟨hHx₀0, hHx₀fix⟩
  have hfix_all :
      ∀ y : ℕ → Bool, thueMorseF.actInf y = y → y = x₀ ∨ y = thueMorseH.actInf x₀ := by
    intro y hy
    cases hy0 : y 0 with
    | false => exact Or.inl (hx₀uniq y ⟨hy0, hy⟩)
    | true => exact Or.inr ((hx₁uniq y ⟨hy0, hy⟩).trans hHx₀_eq_x₁.symm)
  refine ⟨x₀, hx₀0, hx₀fix, hx₀_ne, hHx₀fix, hfix_all, ?_⟩
  let u₁ : ℕ → WordExt Bool := fun n ↦ (thueMorseF ^ (n + 1)).actExt (.ofLetter false)
  let u₂ : ℕ → WordExt Bool := fun n ↦ (thueMorseH * thueMorseF ^ (n + 1)).actExt (.ofLetter false)
  have hlim₁ : Tendsto u₁ atTop (𝓝 (.infinite x₀)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (thueMorseF.tendsto_pow_ofLetter_fixedPoint hflfF hx₀0 hx₀fix)
  have hlim₂ : Tendsto u₂ atTop (𝓝 (.infinite (thueMorseH.actInf x₀))) := by
    have hcont := (thueMorseH.continuous_actExt.tendsto (.infinite x₀)).comp hlim₁
    refine hcont.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def, u₁, u₂]
    rw [Substitution.actExt_mul]
  have horb : letterOrbit S univ = range u₁ ∪ range u₂ := by
    ext v; rw [mem_letterOrbit]; constructor
    · rintro ⟨s, hs, a, -, rfl⟩
      rcases mem_closure_thueMorse_normal_form hs with ⟨n, rfl | rfl⟩ <;> cases a
      · exact Or.inl ⟨n, rfl⟩
      · refine Or.inr ⟨n, ?_⟩
        simp only [u₂, Substitution.actExt_ofLetter, Combinatorics.WordExt.finite.injEq]
        rw [thueMorseH_comm_pow (n + 1), Combinatorics.Substitution.mul_apply,
          thueMorseH_apply_of_false]
      · exact Or.inr ⟨n, rfl⟩
      · refine Or.inl ⟨n, ?_⟩
        simp only [u₁, Substitution.actExt_ofLetter, Combinatorics.WordExt.finite.injEq]
        rw [← thueMorseH_apply_of_false, ← Combinatorics.Substitution.mul_apply,
          mul_assoc thueMorseH, ← thueMorseH_comm_pow (n + 1),
          ← mul_assoc, thueMorseH_mul_self, one_mul]
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨thueMorseF ^ (n + 1), pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)) n,
          false, mem_univ _, rfl⟩
      · refine ⟨thueMorseH * thueMorseF ^ (n + 1), ?_, false, mem_univ _, rfl⟩
        rw [pow_succ', ← mul_assoc, ← thueMorseG_eq_mul.1]
        rcases n with _ | m
        · simpa using Subsemigroup.subset_closure (Or.inr rfl)
        · exact mul_mem (Subsemigroup.subset_closure (Or.inr rfl))
            (pow_succ_mem (Subsemigroup.subset_closure (Or.inl rfl)) m)
  rw [forwardLimitSet_def, forwardLimitSetOf_eq_closure_inter_range_infinite, horb, closure_union,
    union_inter_distrib_right]
  apply Subset.antisymm
  · rintro v (⟨hv₁, ⟨y, rfl⟩⟩ | ⟨hv₂, ⟨y, rfl⟩⟩)
    · rcases closure_range_subset_insert_of_tendsto hlim₁ hv₁ with h | ⟨n, hn⟩
      · exact Or.inl h
      · simp [u₁, Substitution.actExt_ofLetter] at hn
    · rcases closure_range_subset_insert_of_tendsto hlim₂ hv₂ with h | ⟨n, hn⟩
      · exact Or.inr h
      · simp [u₂, Substitution.actExt_ofLetter] at hn
  · rintro v (rfl | rfl)
    · exact Or.inl ⟨mem_closure_of_tendsto hlim₁ (Eventually.of_forall fun n ↦ ⟨n, rfl⟩),
        ⟨x₀, rfl⟩⟩
    · exact Or.inr ⟨mem_closure_of_tendsto hlim₂ (Eventually.of_forall fun n ↦ ⟨n, rfl⟩),
        ⟨thueMorseH.actInf x₀, rfl⟩⟩

/-- Fixed-point classification for the Thue–Morse substitution `thueMorseF`: its set of
infinite-word fixed points consists of precisely `x₀` and `thueMorseH.actInf x₀` (which are
distinct). -/
theorem thueMorseF_fixedPoints_eq :
    ∃ x₀ : ℕ → Bool, x₀ 0 = false ∧ x₀ ≠ thueMorseH.actInf x₀ ∧
      {y : ℕ → Bool | thueMorseF.actInf y = y} = {x₀, thueMorseH.actInf x₀} := by
  obtain ⟨x₀, hx₀0, hx₀fix, hx₀ne, hHx₀fix, hall, -⟩ := forwardLimitSet_closure_thueMorse_eq
  refine ⟨x₀, hx₀0, hx₀ne, Set.ext fun y ↦ ⟨fun hy ↦ hall y hy, ?_⟩⟩
  rintro (rfl | rfl)
  · exact hx₀fix
  · exact hHx₀fix

end ThueMorseExample

end Papers.arxiv_2305_00078
