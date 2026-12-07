module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13657.MutuallyGoodSets

/-!
# Probabilistic Existence of Mutually Good Constrained Sets (Lemma 2)

This module formalizes the probabilistic method argument for Lemma 2
from Ghurumuruhan Ganesan, *"A Probabilistic Model for Data Redundancy in the Feature Domain"*
(`arXiv:2309.13657v1`, lines 384–458), under standard Lean axioms:

1. **Uniform `L`-tuple recursion (displays `(2.15)` and `(2.20)`–`(2.23)`, `main.tex`,
   lines 407–456)**:
   - `validSampleTupleSet_step_measureReal_ge`: step recursion
     $\mathbb{P}(J_{j+1}) \ge (p_j - q_j)\mathbb{P}(J_j)$.
   - `validSampleTupleSet_measureReal_ge_prod` and
     `validSampleTupleSet_measureReal_ge_one_sub_mul_prod_Ico`: iterated product lower bounds on
     $\mathbb{P}(J_L)$, including separation of the initial $(1 - q_0)$ factor.
2. **Lemma 2**:
   - `exists_mutuallyGood_constrained_of_goodFractionConstrained_gt` and
     `exists_mutuallyGood_constrained_of_goodFractionAll_gt`: existence of a mutually good
     `B`-constrained subset of size `L` when `q_{L-1} < p_{L-1}`, under the explicit
     `IsStepExtensibleConstraint` and `IsExteriorGoodnessConstraint` hypotheses.
3. **Counterexamples demonstrating necessity of omitted structural hypotheses**:
   - `counterexample_lemma2_reflexive_goodness`: failure when `IsExteriorGoodnessConstraint` fails.
   - `counterexample_lemma2_asymmetric_constraint`: failure when `IsStepExtensibleConstraint` fails.
-/

public section

namespace Papers.arxiv_2309_13657

open Finset MeasureTheory ProbabilityTheory

variable {U E : Type*}

/-! ### Section 1: Uniform Tuple Sampling Recursion (displays (2.15), (2.20)–(2.23)) -/

private noncomputable def validSampleTupleFinset [Fintype U] [DecidableEq U]
    (f : Finset U → Finset U) (g : U → Finset U → E) (B : Set E) (k : ℕ) :
    Finset (Fin k → U) := by
  classical
  exact Finset.univ.filter fun X ↦ X ∈ validSampleTupleSet f g B k

@[simp]
private lemma mem_validSampleTupleFinset [Fintype U] [DecidableEq U]
    {f : Finset U → Finset U} {g : U → Finset U → E} {B : Set E} {k : ℕ} {X : Fin k → U} :
    X ∈ validSampleTupleFinset f g B k ↔ X ∈ validSampleTupleSet f g B k := by
  classical
  simp [validSampleTupleFinset]

private lemma uniformOn_univ_real_validSampleTupleSet [Fintype U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) (k : ℕ) :
    (uniformOn (Set.univ : Set (Fin k → U))).real (validSampleTupleSet f g B k) =
      (#(validSampleTupleFinset f g B k) : ℝ) / (Fintype.card U : ℝ) ^ k := by
  classical
  have hcoe : (validSampleTupleFinset f g B k : Set (Fin k → U)) = validSampleTupleSet f g B k := by
    ext X
    simp
  rw [Measure.real, ← hcoe, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma image_univ_fin_cons [DecidableEq U] {j : ℕ} (x : U) (X : Fin j → U) :
    (Finset.univ : Finset (Fin (j + 1))).image (Fin.cons x X) =
      insert x ((Finset.univ : Finset (Fin j)).image X) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Finset.mem_insert, eq_comm]

private lemma injective_fin_cons {j : ℕ} {x : U} {X : Fin j → U} (hX : Function.Injective X)
    (hx : ∀ i : Fin j, X i ≠ x) :
    Function.Injective (Fin.cons x X) :=
  Fin.cases
    (Fin.cases (fun _ ↦ rfl) (fun k hab ↦ (hx k hab.symm).elim))
    (fun i ↦ Fin.cases (fun hab ↦ (hx i hab).elim) (fun _ hab ↦ congrArg Fin.succ (hX hab)))

/-- Probabilistic step recursion for the valid sample event `J_{j+1}` under the uniform measure on
`Fin (j + 1) → U` (displays (2.15), (2.20)–(2.23)): `ℙ(J_{j+1}) ≥ (p_j - q_j) * ℙ(J_j)`. -/
theorem validSampleTupleSet_step_measureReal_ge [Fintype U] [DecidableEq U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Nonempty U] {f : Finset U → Finset U}
    {g : U → Finset U → E} {B : Set E} (hf : IsGoodnessFunction f)
    (hstep : IsStepExtensibleConstraint g B) (hext : IsExteriorGoodnessConstraint f g B)
    (j : ℕ) :
    (uniformOn (Set.univ : Set (Fin (j + 1) → U))).real (validSampleTupleSet f g B (j + 1)) ≥
      (goodFractionConstrained f g B j - badFractionConstrained g B j) *
        (uniformOn (Set.univ : Set (Fin j → U))).real (validSampleTupleSet f g B j) := by
  classical
  rw [uniformOn_univ_real_validSampleTupleSet, uniformOn_univ_real_validSampleTupleSet]
  let J := validSampleTupleFinset f g B
  let extSet (X : Fin j → U) : Finset U :=
    f (Finset.univ.image X) \ constraintViolationSet g B (Finset.univ.image X)
  have h_sigma_le : (#((J j).sigma extSet) : ℝ) ≤ #(J (j + 1)) := by
    norm_cast
    refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.2 p.1) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h_eq ↦ ?_)
    · rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp) with ⟨hX, hx⟩
      simp only [J, Finset.mem_coe, mem_validSampleTupleFinset, mem_validSampleTupleSet]
        at hX ⊢
      rcases hX with ⟨hX_inj, hX_good, hX_con⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hx_good, hx_viol⟩
      have hx_notMem : p.2 ∉ Finset.univ.image p.1 :=
        Finset.disjoint_right.mp
          ((isExteriorGoodnessConstraint_def f g B).mp hext (Finset.univ.image p.1)) hx
      rw [image_univ_fin_cons]
      refine ⟨injective_fin_cons hX_inj (fun i hi ↦
          hx_notMem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)),
        hf.isMutuallyGood_insert hX_good hx_good,
        (isStepExtensibleConstraint_def g B).mp hstep _ _ hX_con hx_viol hx_notMem⟩
    · have h2 : p₁.2 = p₂.2 := by
        simpa using congrFun h_eq 0
      have h1 : p₁.1 = p₂.1 := by
        ext i
        simpa using congrFun h_eq i.succ
      exact Sigma.ext h1 (heq_of_eq h2)
  have h_fiber (X : Fin j → U) (hX : X ∈ J j) :
      (goodFractionConstrained f g B j - badFractionConstrained g B j) * (Fintype.card U : ℝ) ≤
        #(extSet X) := by
    simp only [J, mem_validSampleTupleFinset, mem_validSampleTupleSet] at hX
    have hcard : #(Finset.univ.image X) ≤ j :=
      Finset.card_image_le.trans (by simp)
    have h_good := goodFractionConstrained_mul_card_le (f := f) hcard hX.2.2
    have h_bad := le_badFractionConstrained_mul_card hcard hX.2.2
    have h_sdiff_nat :
        #(f (Finset.univ.image X)) ≤
          #(extSet X) + #(constraintViolationSet g B (Finset.univ.image X)) := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro y hy
      simp only [extSet, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have h_sdiff :
        (#(f (Finset.univ.image X)) : ℝ) ≤
          (#(extSet X) : ℝ) + #(constraintViolationSet g B (Finset.univ.image X)) := by
      exact_mod_cast h_sdiff_nat
    linarith
  have h_sum :
      (#(J j) : ℝ) *
        ((goodFractionConstrained f g B j - badFractionConstrained g B j) *
          (Fintype.card U : ℝ)) ≤ #(J (j + 1)) := by
    calc (#(J j) : ℝ) *
          ((goodFractionConstrained f g B j - badFractionConstrained g B j) *
            (Fintype.card U : ℝ))
      _ = ∑ _X ∈ J j,
            (goodFractionConstrained f g B j - badFractionConstrained g B j) *
              (Fintype.card U : ℝ) := by simp
      _ ≤ ∑ X ∈ J j, (#(extSet X) : ℝ) := Finset.sum_le_sum h_fiber
      _ = (#((J j).sigma extSet) : ℝ) := by
          rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ #(J (j + 1)) := h_sigma_le
  have hN_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [ge_iff_le, pow_succ, ← div_div, le_div_iff₀ hN_pos]
  calc (goodFractionConstrained f g B j - badFractionConstrained g B j) *
        ((#(J j) : ℝ) / (Fintype.card U : ℝ) ^ j) * (Fintype.card U : ℝ)
    _ = ((#(J j) : ℝ) *
          ((goodFractionConstrained f g B j - badFractionConstrained g B j) *
            (Fintype.card U : ℝ))) / (Fintype.card U : ℝ) ^ j := by ring
    _ ≤ (#(J (j + 1)) : ℝ) / (Fintype.card U : ℝ) ^ j := by gcongr

/-- Iterated product lower bound on the probability of the valid sample event `J_L` under the
uniform measure on `Fin L → U`. -/
theorem validSampleTupleSet_measureReal_ge_prod [Fintype U] [DecidableEq U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Nonempty U] {f : Finset U → Finset U}
    {g : U → Finset U → E} {B : Set E} (hf : IsGoodnessFunction f)
    (hstep : IsStepExtensibleConstraint g B) (hext : IsExteriorGoodnessConstraint f g B)
    (L : ℕ)
    (hnonneg : ∀ j < L, 0 ≤ goodFractionConstrained f g B j - badFractionConstrained g B j) :
    (uniformOn (Set.univ : Set (Fin L → U))).real (validSampleTupleSet f g B L) ≥
      ∏ j ∈ Finset.range L, (goodFractionConstrained f g B j - badFractionConstrained g B j) := by
  induction L with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, uniformOn_univ_real_validSampleTupleSet]
    have hJ0 : validSampleTupleFinset f g B 0 = Finset.univ := by
      classical
      ext X
      simp only [mem_validSampleTupleFinset, mem_validSampleTupleSet,
        Finset.mem_univ, iff_true]
      exact ⟨fun i ↦ i.elim0, by simp, by simp⟩
    simp [hJ0]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm]
    refine le_trans ?_ (validSampleTupleSet_step_measureReal_ge hf hstep hext k)
    exact mul_le_mul_of_nonneg_left (ih fun j hj ↦ hnonneg j (Nat.lt_succ_of_lt hj))
      (hnonneg k (Nat.lt_succ_self k))

/-- Iterated product lower bound on `ℙ(J_L)` separating the initial factor `1 - q_0`
(`main.tex`, line 455). -/
theorem validSampleTupleSet_measureReal_ge_one_sub_mul_prod_Ico [Fintype U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U] {f : Finset U → Finset U}
    {g : U → Finset U → E} {B : Set E} (hf : IsGoodnessFunction f)
    (hstep : IsStepExtensibleConstraint g B) (hext : IsExteriorGoodnessConstraint f g B)
    {L : ℕ} (hL : 1 ≤ L)
    (hnonneg : ∀ j < L, 0 ≤ goodFractionConstrained f g B j - badFractionConstrained g B j) :
    (uniformOn (Set.univ : Set (Fin L → U))).real (validSampleTupleSet f g B L) ≥
      (1 - badFractionConstrained g B 0) *
        ∏ j ∈ Finset.Ico 1 L,
          (goodFractionConstrained f g B j - badFractionConstrained g B j) := by
  have h := validSampleTupleSet_measureReal_ge_prod hf hstep hext L hnonneg
  have hrange : Finset.range L = insert 0 (Finset.Ico 1 L) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.prod_insert (by simp), goodFractionConstrained_zero hf g B] at h
  exact h

/-! ### Section 2: Lemma 2 and Sharpness Counterexamples -/

/-- **Lemma 2** (`main.tex`, lines 384–394): if `q_{L-1} < p_{L-1}` for
the constrained fractions, under step-extensibility and exteriority, there exists a mutually good
`B`-constrained subset `S ⊆ U` of cardinality `L`. -/
theorem exists_mutuallyGood_constrained_of_goodFractionConstrained_gt [Fintype U] [DecidableEq U]
    [Nonempty U] {f : Finset U → Finset U} {g : U → Finset U → E} {B : Set E}
    (hf : IsGoodnessFunction f) (hstep : IsStepExtensibleConstraint g B)
    (hext : IsExteriorGoodnessConstraint f g B) {L : ℕ} (hL : 1 ≤ L)
    (hpq : badFractionConstrained g B (L - 1) < goodFractionConstrained f g B (L - 1)) :
    ∃ S : Finset U, #S = L ∧ IsMutuallyGood f S ∧ IsConstrainedSet g B S := by
  let _ : MeasurableSpace U := ⊤
  have : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have hpos : ∀ j < L, 0 < goodFractionConstrained f g B j - badFractionConstrained g B j := by
    intro j hj
    have hj_le : j ≤ L - 1 := (Nat.lt_iff_le_pred hL).mp hj
    have hp : goodFractionConstrained f g B (L - 1) ≤ goodFractionConstrained f g B j :=
      goodFractionConstrained_antitone f g B hj_le
    have hq : badFractionConstrained g B j ≤ badFractionConstrained g B (L - 1) :=
      badFractionConstrained_monotone g B hj_le
    linarith
  have hprob_pos :
      0 < (uniformOn (Set.univ : Set (Fin L → U))).real (validSampleTupleSet f g B L) :=
    lt_of_lt_of_le (Finset.prod_pos fun j hj ↦ hpos j (Finset.mem_range.mp hj))
      (validSampleTupleSet_measureReal_ge_prod hf hstep hext L
        fun j hj ↦ (hpos j hj).le)
  have hne : (validSampleTupleSet f g B L).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hprob_pos
    simp [Measure.real] at hprob_pos
  rcases hne with ⟨X, hX⟩
  rw [mem_validSampleTupleSet] at hX
  rcases hX with ⟨hX_inj, hX_good, hX_con⟩
  refine ⟨Finset.univ.image X, ?_, hX_good, hX_con⟩
  rw [Finset.card_image_of_injective _ hX_inj, Finset.card_univ, Fintype.card_fin]

/-- Corollary of Lemma 2 using the unrestricted fractions `goodFractionAll` and
`badFractionAll` (`main.tex`, lines 395–396). -/
theorem exists_mutuallyGood_constrained_of_goodFractionAll_gt [Fintype U] [DecidableEq U]
    [Nonempty U] {f : Finset U → Finset U} {g : U → Finset U → E} {B : Set E}
    (hf : IsGoodnessFunction f) (hstep : IsStepExtensibleConstraint g B)
    (hext : IsExteriorGoodnessConstraint f g B) {L : ℕ} (hL : 1 ≤ L)
    (hpq : badFractionAll g B (L - 1) < goodFractionAll f (L - 1)) :
    ∃ S : Finset U, #S = L ∧ IsMutuallyGood f S ∧ IsConstrainedSet g B S :=
  exists_mutuallyGood_constrained_of_goodFractionConstrained_gt hf hstep hext hL
    (lt_of_le_of_lt (badFractionConstrained_le_badFractionAll g B (L - 1))
      (lt_of_lt_of_le hpq (goodFractionAll_le_goodFractionConstrained f g B (L - 1))))

/-- Counterexample showing that Lemma 2 fails without `IsExteriorGoodnessConstraint`: on
`U = Fin 2` with the reflexive equality goodness function `f(S) = {u | ∀ v ∈ S, u = v}` and
trivial constraint, `q_1 = 0 < 1/2 = p_1`, yet no subset of size `2` is mutually good. -/
theorem counterexample_lemma2_reflexive_goodness :
    let f : Finset (Fin 2) → Finset (Fin 2) :=
      fun S ↦ Finset.univ.filter fun u ↦ ∀ v ∈ S, u = v
    let g : Fin 2 → Finset (Fin 2) → Unit := fun _ _ ↦ ()
    let B : Set Unit := Set.univ
    IsGoodnessFunction f ∧
      badFractionAll g B 1 < goodFractionAll f 1 ∧
      badFractionConstrained g B 1 < goodFractionConstrained f g B 1 ∧
      ¬ ∃ S : Finset (Fin 2), #S = 2 ∧ IsMutuallyGood f S := by
  intro f g B
  have hf : IsGoodnessFunction f := by
    rw [isGoodnessFunction_def]
    refine ⟨fun S₁ S₂ ↦ ?_, fun S₁ S₂ ↦ ?_⟩
    · simp only [f, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h v hv u hu ↦ (h hu v hv).symm, fun h u hu v hv ↦ (h hv u hu).symm⟩
    · ext u
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_inter]
      aesop
  have hbad : badFractionAll g B 1 ≤ 0 := by
    rw [badFractionAll_le_iff]
    intro I _
    have hemp : constraintViolationSet g B I = ∅ := by
      ext x
      simp [B]
    simp [hemp]
  have hgood : (0 : ℝ) < goodFractionAll f 1 := by
    rw [lt_goodFractionAll_iff]
    intro I hI
    rw [zero_mul, Nat.cast_pos]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      decide
    · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
      exact Finset.card_pos.mpr
        ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, fun w hw ↦ (Finset.mem_singleton.mp hw).symm⟩⟩
  have hpq_all : badFractionAll g B 1 < goodFractionAll f 1 := lt_of_le_of_lt hbad hgood
  have hpq_con : badFractionConstrained g B 1 < goodFractionConstrained f g B 1 :=
    lt_of_le_of_lt (badFractionConstrained_le_badFractionAll g B 1)
      (lt_of_lt_of_le hpq_all (goodFractionAll_le_goodFractionConstrained f g B 1))
  refine ⟨hf, hpq_all, hpq_con, ?_⟩
  rintro ⟨S, hS_card, hS_good⟩
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S hS_card
  subst hS_univ
  have h01 := (hf.isMutuallyGood_iff_pairwise.mp hS_good) 0 (by simp) 1 (by simp) (by decide)
  simp [f] at h01

/-- Counterexample showing that Lemma 2 fails without `IsStepExtensibleConstraint`: on `U = Fin 3`
with the irreflexive exterior goodness function `f(S) = Finset.univ \ S` and the directed cyclic
constraint allowing `{v} ∪ {x}` only when `x = v` or `x = v + 1`, `q_1 = 1/3 < 2/3 = p_1`, yet no
subset of size `2` is `B`-constrained. -/
theorem counterexample_lemma2_asymmetric_constraint :
    let f : Finset (Fin 3) → Finset (Fin 3) := fun S ↦ Finset.univ \ S
    let g : Fin 3 → Finset (Fin 3) → ℕ :=
      fun x I ↦ if I = ∅ ∨ ∃ v ∈ I, I = {v} ∧ (x = v ∨ x = v + 1) then 1 else 0
    let B : Set ℕ := {1}
    IsGoodnessFunction f ∧
      IsIrreflexiveGoodness f ∧
      badFractionAll g B 1 < goodFractionAll f 1 ∧
      badFractionConstrained g B 1 < goodFractionConstrained f g B 1 ∧
      ¬ ∃ S : Finset (Fin 3), #S = 2 ∧ IsConstrainedSet g B S := by
  intro f g B
  have hf : IsGoodnessFunction f := by
    rw [isGoodnessFunction_def]
    refine ⟨fun S₁ S₂ ↦ ?_, fun S₁ S₂ ↦ ?_⟩
    · simp only [f, Finset.subset_sdiff, Finset.subset_univ, true_and, disjoint_comm]
    · ext u
      simp [f, not_or]
  have hirr : IsIrreflexiveGoodness f := by
    rw [isIrreflexiveGoodness_def]
    exact fun x ↦ by simp [f]
  have hbad_le : badFractionAll g B 1 ≤ 1 / 3 := by
    rw [badFractionAll_le_iff]
    intro I hI
    rw [Fintype.card_fin]
    have hcard : #(constraintViolationSet g B I) ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        have hemp : constraintViolationSet g B ∅ = ∅ := by
          ext x
          simp [g, B]
        simp [hemp]
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        have hsub : constraintViolationSet g B {v} ⊆ {v + 2} := by
          intro x hx
          rw [mem_constraintViolationSet] at hx
          change g x {v} ≠ 1 at hx
          clear hI h1
          revert hx
          dsimp [g]
          revert x v
          decide
        exact (Finset.card_le_card hsub).trans (by simp)
    norm_num
    exact hcard
  have hgood_ge : (2 : ℝ) / 3 ≤ goodFractionAll f 1 := by
    rw [le_goodFractionAll_iff]
    intro I hI
    rw [Fintype.card_fin]
    have hnat : 2 ≤ #(f I) := by
      have hcard : #(f I) = 3 - #I := by
        simp [f, Finset.card_sdiff]
      omega
    norm_num
    exact hnat
  have hpq_all : badFractionAll g B 1 < goodFractionAll f 1 := by linarith
  have hpq_con : badFractionConstrained g B 1 < goodFractionConstrained f g B 1 :=
    lt_of_le_of_lt (badFractionConstrained_le_badFractionAll g B 1)
      (lt_of_lt_of_le hpq_all (goodFractionAll_le_goodFractionConstrained f g B 1))
  refine ⟨hf, hirr, hpq_all, hpq_con, ?_⟩
  rintro ⟨S, hS_card, hS_con⟩
  rw [isConstrainedSet_def] at hS_con
  rcases Finset.card_eq_two.mp hS_card with ⟨a, b, hab, rfl⟩
  have ha := hS_con a (by simp)
  have hb := hS_con b (by simp)
  rw [Finset.erase_insert (by simp [hab])] at ha
  have h_erase_b : (insert a ({b} : Finset (Fin 3))).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [h_erase_b] at hb
  change g a {b} = 1 at ha
  change g b {a} = 1 at hb
  clear hS_card hS_con h_erase_b
  revert ha hb
  dsimp [g]
  revert hab a b
  decide

end Papers.arxiv_2309_13657
