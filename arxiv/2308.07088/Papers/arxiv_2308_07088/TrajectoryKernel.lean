module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.MultiStepGospa

/-!
# Causal Trajectory Concatenation and Conditional Markov Kernels

This module formalizes finite trajectory prefix/suffix splitting (`appendVec`, `consTailEquiv`)
and causal conditional trajectory Markov kernels (`trajStepKernel`, `condTrajKernel`) given an
observation history `h : Fin t → Z` under action sequence `a : Fin T → A`, supporting the
open-loop and closed-loop Bellman formulations in `arXiv:2308.07088` (Section 6).

## Main declarations

- `Papers.arxiv_2308_07088.appendVec`, `Papers.arxiv_2308_07088.consTailEquiv`:
  concatenation of length-`t` prefixes with length-`(T - t)` suffixes and tail-splitting
  equivalence.
- `Papers.arxiv_2308_07088.measurable_finSnoc_right`,
  `Papers.arxiv_2308_07088.measurable_finSnoc_uncurry`,
  `Papers.arxiv_2308_07088.trajMeasure_zero`:
  measurability of `Fin.snoc` and base-case evaluation of `trajMeasure`.
- `Papers.arxiv_2308_07088.trajStepKernel`, `Papers.arxiv_2308_07088.condTrajKernel`,
  `Papers.arxiv_2308_07088.condTrajKernel_self`,
  `Papers.arxiv_2308_07088.condTrajKernel_succ`,
  `Papers.arxiv_2308_07088.trajMeasure_bind_condTrajKernel`,
  `Papers.arxiv_2308_07088.condTrajKernel_zero`,
  `Papers.arxiv_2308_07088.condTrajKernel_prefix_map`,
  `Papers.arxiv_2308_07088.integral_condTrajKernel_prefix`,
  `Papers.arxiv_2308_07088.integral_condTrajKernel_succ`:
  causal conditional trajectory Markov kernel, marginal binding identity, prefix consistency,
  and one-step integral disintegration.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 6.1–6.2.1 (eqs. `(933)`, `(981)-(1082)`): `appendVec`, `consTailEquiv`,
    `condTrajKernel`, `trajMeasure_bind_condTrajKernel`, `integral_condTrajKernel_succ`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section PrefixAppend

/-- Concatenates a length-`t` prefix `h` and a length-`(T - t)` suffix `b` into a length-`T`
trajectory (`t ≤ T`). -/
def appendVec {X : Type*} {t T : ℕ} (ht : t ≤ T) (h : Fin t → X)
    (b : Fin (T - t) → X) : Fin T → X :=
  fun i ↦ if hi : i.1 < t then h ⟨i.1, hi⟩ else b ⟨i.1 - t, by omega⟩

/-- Unfolding of `appendVec`. -/
lemma appendVec_def {X : Type*} {t T : ℕ} (ht : t ≤ T) (h : Fin t → X)
    (b : Fin (T - t) → X) :
    appendVec ht h b = fun i ↦ if hi : i.1 < t then h ⟨i.1, hi⟩ else b ⟨i.1 - t, by omega⟩ := by
  rfl

/-- Coordinatewise evaluation of `appendVec`. -/
@[simp]
lemma appendVec_apply {X : Type*} {t T : ℕ} (ht : t ≤ T) (h : Fin t → X)
    (b : Fin (T - t) → X) (i : Fin T) :
    appendVec ht h b i = if hi : i.1 < t then h ⟨i.1, hi⟩ else b ⟨i.1 - t, by omega⟩ := by
  rfl

/-- Taking the length-`t` prefix of `appendVec ht h b` recovers `h`. -/
@[simp]
lemma prefixFun_appendVec {X : Type*} {t T : ℕ} (ht : t ≤ T) (h : Fin t → X)
    (b : Fin (T - t) → X) :
    prefixFun t ht (appendVec ht h b) = h := by
  ext i
  simp [prefixFun_apply, appendVec_apply, i.2]

/-- Appending a full-length suffix to an empty prefix returns the suffix. -/
@[simp]
lemma appendVec_zero {X : Type*} {T : ℕ} (h : Fin 0 → X) (b : Fin (T - 0) → X) :
    appendVec (Nat.zero_le T) h b = b := by
  ext i
  simp [appendVec_apply]

/-- Appending an empty suffix to a full-length prefix returns the prefix. -/
@[simp]
lemma appendVec_self {X : Type*} {T : ℕ} (ht : T ≤ T) (h : Fin T → X)
    (b : Fin (T - T) → X) :
    appendVec ht h b = h := by
  ext i
  simp [appendVec_apply, i.2]

/-- Moving one coordinate from the head of the suffix (`Fin.cons x b`) to the end of the prefix
(`Fin.snoc h x`) leaves `appendVec` unchanged. -/
@[simp]
lemma appendVec_snoc_cons {X : Type*} {t T : ℕ} (ht : t ≤ T) (ht1 : t + 1 ≤ T)
    (h : Fin t → X) (x : X) (b : Fin (T - (t + 1)) → X) :
    appendVec ht h (Fin.cons (α := fun _ ↦ X) x b ∘ Fin.cast (by omega)) =
      appendVec ht1 (Fin.snoc (α := fun _ ↦ X) h x) b := by
  ext i
  simp only [appendVec_apply, Function.comp_apply, Fin.cast_mk]
  by_cases hi : i.1 < t
  · have hi1 : i.1 < t + 1 := by omega
    simp only [hi, ↓reduceDIte, hi1]
    have hcast : (⟨i.1, hi1⟩ : Fin (t + 1)) = Fin.castSucc ⟨i.1, hi⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · simp only [hi, ↓reduceDIte]
    by_cases heq : i.1 = t
    · have hi1 : i.1 < t + 1 := by omega
      simp only [hi1, ↓reduceDIte]
      have h0 : (⟨i.1 - t, by omega⟩ : Fin (T - (t + 1) + 1)) = 0 := by
        ext; simp [heq]
      have hlast : (⟨i.1, hi1⟩ : Fin (t + 1)) = Fin.last t := by
        ext; simp [heq]
      rw [h0, hlast, Fin.cons_zero, Fin.snoc_last]
    · have hi1 : ¬ i.1 < t + 1 := by omega
      simp only [hi1, ↓reduceDIte]
      have hsucc : (⟨i.1 - t, by omega⟩ : Fin (T - (t + 1) + 1)) =
          Fin.succ ⟨i.1 - (t + 1), by omega⟩ := by
        ext; simp; omega
      rw [hsucc, Fin.cons_succ]

/-- Canonical equivalence splitting a length-`(T - t)` suffix (`t + 1 ≤ T`) into its first action
and its length-`(T - (t + 1))` tail. -/
def consTailEquiv (t T : ℕ) (ht1 : t + 1 ≤ T) (X : Type*) :
    (X × (Fin (T - (t + 1)) → X)) ≃ (Fin (T - t) → X) where
  toFun p := Fin.cons (α := fun _ ↦ X) p.1 p.2 ∘ Fin.cast (by omega)
  invFun b := (b ⟨0, by omega⟩, fun j ↦ b ⟨j.1 + 1, by omega⟩)
  left_inv p := by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · have h0 : (Fin.cast (by omega : T - t = T - (t + 1) + 1) ⟨0, by omega⟩ :
          Fin (T - (t + 1) + 1)) = 0 := by ext; simp
      simp [h0]
    · have hs : (Fin.cast (by omega : T - t = T - (t + 1) + 1) ⟨j.1 + 1, by omega⟩ :
          Fin (T - (t + 1) + 1)) = Fin.succ j := by ext; simp
      simp [hs]
  right_inv b := by
    ext i
    simp only [Function.comp_apply]
    rcases Fin.eq_zero_or_eq_succ
        (Fin.cast (by omega : T - t = T - (t + 1) + 1) i) with h0 | ⟨j, hj⟩
    · have hi0 : i.1 = 0 := by simpa using congrArg Fin.val h0
      rw [h0, Fin.cons_zero]
      congr 1; ext; exact hi0.symm
    · have hij : i.1 = j.1 + 1 := by simpa using congrArg Fin.val hj
      rw [hj, Fin.cons_succ]
      congr 1; ext; exact hij.symm

/-- Evaluation of `consTailEquiv`. -/
@[simp]
lemma consTailEquiv_apply (t T : ℕ) (ht1 : t + 1 ≤ T) (X : Type*)
    (p : X × (Fin (T - (t + 1)) → X)) :
    consTailEquiv t T ht1 X p =
      Fin.cons (α := fun _ ↦ X) p.1 p.2 ∘ Fin.cast (by omega) := by
  rfl

end PrefixAppend

section ConditionalKernel

variable {Z A : Type*} [MeasurableSpace Z]

/-- Appending a single coordinate via `Fin.snoc h` is measurable. -/
lemma measurable_finSnoc_right {X : Type*} [MeasurableSpace X] {t : ℕ} (h : Fin t → X) :
    Measurable (fun x : X ↦ Fin.snoc (α := fun _ ↦ X) h x) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_id
  · simp [Fin.snoc_castSucc]

/-- Jointly uncurried `Fin.snoc` is measurable on `(Fin t → X) × X`. -/
lemma measurable_finSnoc_uncurry {X : Type*} [MeasurableSpace X] {t : ℕ} :
    Measurable (fun p : (Fin t → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- At `t = 0`, `trajMeasure` is a Dirac mass at the unique empty trajectory. -/
@[simp]
lemma trajMeasure_zero
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (a : Fin 0 → A) :
    trajMeasure step 0 a = Measure.dirac (fun i ↦ Fin.elim0 i) := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hsub : s = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
    subst hsub
    simp [measure_univ]

/-- One-step trajectory extension kernel appending the `t`-th measurement to prefix `h`. -/
noncomputable def trajStepKernel
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (t : ℕ) (a : Fin (t + 1) → A) : Kernel (Fin t → Z) (Fin (t + 1) → Z) :=
  (Kernel.id ×ₖ step t a).map
    (fun p : (Fin t → Z) × Z ↦ Fin.snoc (α := fun _ ↦ Z) p.1 p.2)

/-- Evaluating `trajStepKernel` at `h` pushes forward `step t a h` along `Fin.snoc h`. -/
lemma trajStepKernel_apply
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t : ℕ) (a : Fin (t + 1) → A) (h : Fin t → Z) :
    trajStepKernel step t a h = (step t a h).map (Fin.snoc (α := fun _ ↦ Z) h) := by
  ext s hs
  rw [trajStepKernel, Kernel.map_apply' _ measurable_finSnoc_uncurry _ hs, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_apply (measurable_finSnoc_right h) hs,
    Measure.map_apply (measurable_const.prodMk measurable_id : Measurable (Prod.mk h))
      (hs.preimage measurable_finSnoc_uncurry)]
  rfl

/-- `trajStepKernel` is a Markov kernel whenever `step t a` is a Markov kernel. -/
instance instIsMarkovKernel_trajStepKernel
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t : ℕ) (a : Fin (t + 1) → A) :
    IsMarkovKernel (trajStepKernel step t a) :=
  Kernel.IsMarkovKernel.map _ measurable_finSnoc_uncurry

private noncomputable def condTrajKernelAux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (a : Fin T → A) :
    (k t : ℕ) → (ht : t + k = T) → Kernel (Fin t → Z) (Fin T → Z)
  | 0, t, ht =>
      Kernel.deterministic
        (fun (h : Fin t → Z) (i : Fin T) ↦ h (Fin.cast ht.symm i))
        (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.cast ht.symm i))
  | k + 1, t, ht =>
      (condTrajKernelAux step T a k (t + 1) (by omega)) ∘ₖ
        (trajStepKernel step t (prefixFun (t + 1) (by omega) a))

private lemma condTrajKernelAux_congr_k
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (a : Fin T → A) {k₁ k₂ t : ℕ} (hk : k₁ = k₂)
    (ht₁ : t + k₁ = T) (ht₂ : t + k₂ = T) :
    condTrajKernelAux step T a k₁ t ht₁ = condTrajKernelAux step T a k₂ t ht₂ := by
  subst hk
  rfl

private lemma isMarkovKernel_condTrajKernelAux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ) (a : Fin T → A) :
    ∀ (k t : ℕ) (ht : t + k = T), IsMarkovKernel (condTrajKernelAux step T a k t ht)
  | 0, _, _ => Kernel.isMarkovKernel_deterministic _
  | k + 1, t, ht => by
      have := isMarkovKernel_condTrajKernelAux step T a k (t + 1) (by omega)
      have := instIsMarkovKernel_trajStepKernel step t (prefixFun (t + 1) (by omega) a)
      exact Kernel.IsMarkovKernel.comp _ _

/-- Conditional trajectory Markov kernel on `Fin T → Z` given observation history `h : Fin t → Z`
under action sequence `a : Fin T → A` (`t ≤ T`). -/
noncomputable def condTrajKernel
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T t : ℕ) (ht : t ≤ T) (a : Fin T → A) : Kernel (Fin t → Z) (Fin T → Z) :=
  condTrajKernelAux step T a (T - t) t (by omega)

/-- `condTrajKernel` is a Markov kernel whenever every `step` kernel is Markov. -/
instance instIsMarkovKernel_condTrajKernel
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T t : ℕ) (ht : t ≤ T) (a : Fin T → A) :
    IsMarkovKernel (condTrajKernel step T t ht a) :=
  isMarkovKernel_condTrajKernelAux step T a (T - t) t (by omega)

/-- At `t = T`, `condTrajKernel` reduces to a Dirac point mass at `h`. -/
@[simp]
lemma condTrajKernel_self
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (ht : T ≤ T) (a : Fin T → A) (h : Fin T → Z) :
    condTrajKernel step T T ht a h = Measure.dirac h := by
  have hk : T - T = 0 := Nat.sub_self T
  rw [condTrajKernel, condTrajKernelAux_congr_k step T a hk (by omega) (Nat.add_zero T),
    condTrajKernelAux, Kernel.deterministic_apply]
  congr 1

/-- One-step Markov kernel composition equation for `condTrajKernel` (`t + 1 ≤ T`). -/
lemma condTrajKernel_succ
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a : Fin T → A) :
    condTrajKernel step T t ht a =
      (condTrajKernel step T (t + 1) ht1 a) ∘ₖ
        (trajStepKernel step t (prefixFun (t + 1) ht1 a)) := by
  rw [condTrajKernel,
    condTrajKernelAux_congr_k step T a (by omega : T - t = (T - (t + 1)) + 1)
      (by omega) (by omega),
    condTrajKernelAux]
  rfl

private lemma trajMeasure_bind_condTrajKernel_aux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ) (a : Fin T → A) :
    ∀ (k t : ℕ) (ht : t + k = T) (htT : t ≤ T),
      (trajMeasure step t (prefixFun t htT a)).bind (condTrajKernelAux step T a k t ht) =
        trajMeasure step T a
  | 0, t, ht, htT => by
      obtain rfl : t = T := by omega
      have hpref : prefixFun t htT a = a := prefixFun_refl t a
      rw [hpref, condTrajKernelAux]
      have hdet : (fun (h : Fin t → Z) (i : Fin t) ↦ h (Fin.cast ht.symm i)) = id := by
        ext h i; rfl
      rw [Kernel.deterministic_congr hdet, Measure.bind_congr_right
        (ae_of_all _ fun h ↦ Kernel.deterministic_apply (hf := measurable_id) h)]
      exact Measure.bind_dirac
  | k + 1, t, ht, htT => by
      have ht1 : t + 1 ≤ T := by omega
      have hinit : Fin.init (prefixFun (t + 1) ht1 a) = prefixFun t htT a := by
        ext i; simp only [Fin.init, prefixFun_apply]; rfl
      have hstep : (trajMeasure step t (prefixFun t htT a)).bind
          (trajStepKernel step t (prefixFun (t + 1) ht1 a)) =
          trajMeasure step (t + 1) (prefixFun (t + 1) ht1 a) := by
        rw [trajMeasure_succ, hinit]
        refine Measure.bind_congr_right (ae_of_all _ fun h ↦ ?_)
        exact trajStepKernel_apply step t (prefixFun (t + 1) ht1 a) h
      rw [condTrajKernelAux]
      have hcomp_bind : (trajMeasure step t (prefixFun t htT a)).bind
          ((condTrajKernelAux step T a k (t + 1) (by omega)) ∘ₖ
            (trajStepKernel step t (prefixFun (t + 1) ht1 a))) =
          ((trajMeasure step t (prefixFun t htT a)).bind
            (trajStepKernel step t (prefixFun (t + 1) ht1 a))).bind
              (condTrajKernelAux step T a k (t + 1) (by omega)) := by
        rw [Measure.bind_bind
          (trajStepKernel step t (prefixFun (t + 1) ht1 a)).measurable.aemeasurable
          (condTrajKernelAux step T a k (t + 1) (by omega)).measurable.aemeasurable]
        refine Measure.bind_congr_right (ae_of_all _ fun h ↦ ?_)
        exact Kernel.comp_apply _ _ h
      rw [hcomp_bind, hstep]
      exact trajMeasure_bind_condTrajKernel_aux step T a k (t + 1) (by omega) ht1

/-- Binding the `t`-step marginal trajectory law with `condTrajKernel` recovers `trajMeasure`. -/
theorem trajMeasure_bind_condTrajKernel
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T t : ℕ) (ht : t ≤ T) (a : Fin T → A) :
    (trajMeasure step t (prefixFun t ht a)).bind (condTrajKernel step T t ht a) =
      trajMeasure step T a :=
  trajMeasure_bind_condTrajKernel_aux step T a (T - t) t (by omega) ht

/-- At `t = 0`, `condTrajKernel` evaluated at the empty history equals `trajMeasure step T a`. -/
@[simp]
theorem condTrajKernel_zero
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ) (a : Fin T → A) :
    (condTrajKernel step T 0 (Nat.zero_le T) a) (fun i ↦ Fin.elim0 i) =
      trajMeasure step T a := by
  have hbind := trajMeasure_bind_condTrajKernel step T 0 (Nat.zero_le T) a
  rw [trajMeasure_zero, Measure.dirac_bind (condTrajKernel step T 0 (Nat.zero_le T) a).measurable]
    at hbind
  exact hbind

private lemma condTrajKernelAux_prefix_map
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ) (a : Fin T → A) :
    ∀ (k t : ℕ) (ht : t + k = T) (htT : t ≤ T) (h : Fin t → Z),
      ((condTrajKernelAux step T a k t ht) h).map (prefixFun t htT) = Measure.dirac h
  | 0, t, ht, htT, h => by
      rw [condTrajKernelAux, Kernel.deterministic_apply,
        Measure.map_dirac' (measurable_prefixFun t htT)]
      congr 1
      ext i
      simp [prefixFun_apply]
  | k + 1, t, ht, htT, h => by
      have ht1 : t + 1 ≤ T := by omega
      have hcomp_pref : (prefixFun t htT : (Fin T → Z) → Fin t → Z) =
          Fin.init ∘ prefixFun (t + 1) ht1 := by
        ext z i; simp only [Function.comp_apply, Fin.init, prefixFun_apply]; rfl
      have hcomp_snoc :
          (Fin.init ∘ fun x : Z ↦ Fin.snoc (α := fun _ ↦ Z) h x) = fun _ ↦ h := by
        ext x; simp [Fin.init_snoc]
      have hm_init : Measurable (Fin.init : (Fin (t + 1) → Z) → (Fin t → Z)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)
      rw [condTrajKernelAux, Kernel.comp_apply,
        Measure.map_bind (condTrajKernelAux step T a k (t + 1) (by omega)).measurable.aemeasurable
          (measurable_prefixFun t htT).aemeasurable]
      have hinner :
          (fun h' : Fin (t + 1) → Z ↦
            ((condTrajKernelAux step T a k (t + 1) (by omega)) h').map (prefixFun t htT)) =
            fun h' ↦ Measure.dirac (Fin.init h') := by
        ext h' s hs
        rw [hcomp_pref, ← Measure.map_map hm_init (measurable_prefixFun (t + 1) ht1),
          condTrajKernelAux_prefix_map step T a k (t + 1) (by omega) ht1 h',
          Measure.map_dirac' hm_init]
      rw [hinner, trajStepKernel_apply,
        Measure.bind_dirac_eq_map _ hm_init,
        Measure.map_map hm_init (measurable_finSnoc_right h),
        hcomp_snoc, Measure.map_const, measure_univ, one_smul]

/-- Pushing `condTrajKernel step T t ht a h` forward to the length-`t` prefix yields
`Measure.dirac h`. -/
lemma condTrajKernel_prefix_map
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T t : ℕ) (ht : t ≤ T) (a : Fin T → A)
    (h : Fin t → Z) :
    ((condTrajKernel step T t ht a) h).map (prefixFun t ht) = Measure.dirac h :=
  condTrajKernelAux_prefix_map step T a (T - t) t (by omega) ht h

/-- Any measurable function depending only on the length-`t` prefix integrates to its value at `h`
under `condTrajKernel step T t ht a h`. -/
lemma integral_condTrajKernel_prefix
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T t : ℕ) (ht : t ≤ T) (a : Fin T → A)
    (h : Fin t → Z) {g : (Fin t → Z) → ℝ} (hg : Measurable g) :
    ∫ z, g (prefixFun t ht z) ∂(condTrajKernel step T t ht a h) = g h := by
  have hg_sm : StronglyMeasurable g := hg.stronglyMeasurable
  calc
    ∫ z, g (prefixFun t ht z) ∂(condTrajKernel step T t ht a h)
        = ∫ y, g y ∂(((condTrajKernel step T t ht a) h).map (prefixFun t ht)) :=
      (integral_map (measurable_prefixFun t ht).aemeasurable hg_sm.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂Measure.dirac h := by rw [condTrajKernel_prefix_map]
    _ = g h := integral_dirac' g h hg_sm

/-- One-step integral disintegration for `condTrajKernel` when `t + 1 ≤ T`. -/
theorem integral_condTrajKernel_succ
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T)
    (a : Fin T → A) (h : Fin t → Z) {F : (Fin T → Z) → ℝ}
    (hf : Integrable F (condTrajKernel step T t ht a h)) :
    ∫ z, F z ∂(condTrajKernel step T t ht a h) =
      ∫ z_t, ∫ z, F z ∂(condTrajKernel step T (t + 1) ht1 a (Fin.snoc h z_t))
        ∂(step t (prefixFun (t + 1) ht1 a) h) := by
  rw [condTrajKernel_succ step T t ht ht1 a] at hf ⊢
  have hint := hf.integral_comp
  rw [trajStepKernel_apply] at hint
  rw [Kernel.integral_comp hf, trajStepKernel_apply]
  exact integral_map (measurable_finSnoc_right h).aemeasurable hint.aestronglyMeasurable

end ConditionalKernel

end Papers.arxiv_2308_07088
