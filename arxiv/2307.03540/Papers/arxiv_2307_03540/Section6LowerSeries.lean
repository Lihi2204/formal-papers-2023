module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Catino, Marzia Mazzotta, Paola
   Stefanelli, "Solutions of the Yang-Baxter equation and strong semilattices of skew braces",
   arXiv:2307.03540, https://arxiv.org/abs/2307.03540, DOI:
   https://doi.org/10.1007/s00009-024-02611-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.WeakBrace.DualExt
public import PaperLib.Algebra.SkewBrace.Series
public import PaperLib.Algebra.SkewBrace.Nilpotency
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2307_03540.Section1Basics
public import Papers.arxiv_2307_03540.Section2StructureYBE
public import Papers.arxiv_2307_03540.Section3IdealsQuotients
public import Papers.arxiv_2307_03540.Section4LeftIdeals
public import Papers.arxiv_2307_03540.Section6Annihilator

/-!
# Section 6 (Part II): Lower Annihilator Series and Strong Semilattice Criterion

Formalization of the lower annihilator series, `teo_nilp`, and strong semilattice annihilator
nilpotency results from Section 6 of Catino, Mazzotta, and Stefanelli (`arXiv:2307.03540`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gammaStep`, `lowerAnnSeries`, `lowerAnnIdeal`, `lemma_MN_iff`, `lemma_MN`,
  `lemma_GAMMA_somma`: lower annihilator series $\Gamma_k(I)$, ideal invariance (`prop_gamma`),
  quotient adjunction, and join additivity.
- `IsAnnihilatorSeries`, `teo_nilp`, `upperAnnSeries_isAnnihilatorSeries`,
  `exists_isAnnihilatorSeries_iff`, `lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top`,
  `isAnnihilatorNilpotent_iff_lowerAnnIdeal`,
  `annihilatorNilpotencyIndex_eq_sInf_lowerAnnIdeal_succ`: annihilator series bounds,
  nilpotency characterization, and index correspondence.
- `mem_upperAnnSeries_strongSemilattice_iff`, `annihilator_nilp_balpha_forward`,
  `DihedralBraceFiber`, `dihedralBundle`, `annihilator_nilp_balpha_infinite_counterexample`,
  `annihilator_nilp_balpha_converse_of_bddAbove`, `annihilator_nilp_balpha_of_finite`,
  `exists_nontrivial_isAnnihilatorSeries_witness`: strong semilattice criterion,
  infinite-semilattice dihedral counterexample, bounded/finite sharp repairs, and a concrete
  index-2 non-abelian non-skew witness.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open WeakLeftBrace AddInverseSemigroup InverseSemigroup
open scoped Pointwise commutatorElement

/-! ### 5. Lower Annihilator Series and Fundamental Lemmas -/

section LowerAnnihilatorSeries

private lemma subset_addClosure_aux {T : Type*} [AddInverseSemigroup T] {s : Set T} :
    s ⊆ AddInverseSemigroup.addClosure s := fun _ hx ↦ by
  rw [AddInverseSemigroup.addClosure_def]; exact fun _ _ hs ↦ hs hx

private lemma addClosure_subset_iff_aux {T : Type*} [AddInverseSemigroup T] {s U : Set T}
    (hU : AddInverseSemigroup.IsAddInverseSubsemigroup U) :
    AddInverseSemigroup.addClosure s ⊆ U ↔ s ⊆ U :=
  ⟨fun h ↦ subset_addClosure_aux.trans h, fun h _ hx ↦ by
    rw [AddInverseSemigroup.addClosure_def] at hx; exact hx U hU h⟩

/-- One step $\Gamma(I)$ of the lower annihilator series of a subset $I \subseteq S$. -/
def gammaStep (S : Type*) [WeakLeftBrace S] (I : Set S) : Set S :=
  AddInverseSemigroup.addClosure
    {z : S | ∃ x ∈ I, ∃ s : S,
      braceDot x s = z ∨ braceDot s x = z ∨ AddInverseSemigroup.addComm x s = z}

theorem gammaStep_def (S : Type*) [WeakLeftBrace S] (I : Set S) :
    gammaStep S I = AddInverseSemigroup.addClosure {z : S | ∃ x ∈ I, ∃ s : S,
      braceDot x s = z ∨ braceDot s x = z ∨ AddInverseSemigroup.addComm x s = z} := by rfl

theorem isAddInverseSubsemigroup_gammaStep {S : Type*} [WeakLeftBrace S] (I : Set S) :
    AddInverseSemigroup.IsAddInverseSubsemigroup (gammaStep S I) :=
  AddInverseSemigroup.isAddInverseSubsemigroup_addClosure _

theorem gammaStep_subset_iff {S : Type*} [WeakLeftBrace S] {I T : Set S}
    (hT : AddInverseSemigroup.IsAddInverseSubsemigroup T) :
    gammaStep S I ⊆ T ↔ ∀ x ∈ I, ∀ s : S,
      braceDot x s ∈ T ∧ braceDot s x ∈ T ∧ AddInverseSemigroup.addComm x s ∈ T := by
  rw [gammaStep_def, addClosure_subset_iff_aux hT]
  refine ⟨fun h x hx s ↦ ⟨h ⟨x, hx, s, Or.inl rfl⟩, h ⟨x, hx, s, Or.inr (Or.inl rfl)⟩,
      h ⟨x, hx, s, Or.inr (Or.inr rfl)⟩⟩, ?_⟩
  rintro h _ ⟨x, hx, s, rfl | rfl | rfl⟩; exacts [(h x hx s).1, (h x hx s).2.1, (h x hx s).2.2]

@[elab_as_elim]
theorem gammaStep_induction {S : Type*} [WeakLeftBrace S] {I : Set S} {p : S → Prop}
    (dotLeft : ∀ x ∈ I, ∀ s : S, p (braceDot x s))
    (dotRight : ∀ x ∈ I, ∀ s : S, p (braceDot s x))
    (comm : ∀ x ∈ I, ∀ s : S, p (AddInverseSemigroup.addComm x s))
    (add : ∀ u v : S, p u → p v → p (u + v))
    (neg : ∀ u : S, p u → p (-u)) {z : S} (hz : z ∈ gammaStep S I) : p z := by
  rw [gammaStep_def, AddInverseSemigroup.addClosure_def] at hz
  refine hz {y : S | p y} (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
    ⟨fun _ _ hu hv ↦ add _ _ hu hv, fun _ hu ↦ neg _ hu⟩) ?_
  rintro _ ⟨x, hx, s, rfl | rfl | rfl⟩; exacts [dotLeft x hx s, dotRight x hx s, comm x hx s]

theorem gammaStep_mono {S : Type*} [WeakLeftBrace S] {I J : Set S} (h : I ⊆ J) :
    gammaStep S I ⊆ gammaStep S J :=
  (gammaStep_subset_iff (isAddInverseSubsemigroup_gammaStep J)).mpr fun x hx s ↦
    ⟨subset_addClosure_aux ⟨x, h hx, s, Or.inl rfl⟩,
     subset_addClosure_aux ⟨x, h hx, s, Or.inr (Or.inl rfl)⟩,
     subset_addClosure_aux ⟨x, h hx, s, Or.inr (Or.inr rfl)⟩⟩

/-- Set-level **lower annihilator series** $\Gamma_k(I)$ of a subset $I \subseteq S$. -/
def lowerAnnSeries (S : Type*) [WeakLeftBrace S] (I : Set S) : ℕ → Set S
  | 0 => I
  | k + 1 => gammaStep S (lowerAnnSeries S I k)

theorem lowerAnnSeries_def (S : Type*) [WeakLeftBrace S] (I : Set S) (k : ℕ) :
    lowerAnnSeries S I k = Nat.rec I (fun _ ↦ gammaStep S) k := by
  induction k with | zero => rfl | succ _ ih => exact congrArg (gammaStep S) ih

@[simp, grind =] theorem lowerAnnSeries_zero (S : Type*) [WeakLeftBrace S] (I : Set S) :
    lowerAnnSeries S I 0 = I := by rfl

@[simp, grind =] theorem lowerAnnSeries_succ (S : Type*) [WeakLeftBrace S] (I : Set S) (k : ℕ) :
    lowerAnnSeries S I (k + 1) = gammaStep S (lowerAnnSeries S I k) := by rfl

theorem lowerAnnSeries_mono {S : Type*} [WeakLeftBrace S] {I J : Set S} (h : I ⊆ J) (k : ℕ) :
    lowerAnnSeries S I k ⊆ lowerAnnSeries S J k := by
  induction k with | zero => exact h | succ _ ih => exact gammaStep_mono ih

private lemma gammaStep_subset_ideal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) : gammaStep S (I : Set S) ⊆ (I : Set S) := by
  have hSub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
    ⟨fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha⟩
  refine (gammaStep_subset_iff hSub).mpr fun x hx s ↦
    ⟨(lemma_ideali_2 hD I).2 (braceDot_mem_dotClosure hx (Set.mem_univ s)),
     (lemma_ideali_2 hD I).1 (braceDot_mem_dotClosure (Set.mem_univ s) hx), ?_⟩
  have heq : AddInverseSemigroup.addComm x s = -x + (-s + x + s) := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg]; simp only [add_assoc]
  exact heq ▸ I.add_mem (I.neg_mem hx) (I.add_conj_mem hx s)

private lemma gammaStep_idempotents_subset {S : Type*} [WeakLeftBrace S]
    (I : WeakLeftBrace.Ideal S) :
    InverseSemigroup.idempotents S ⊆ gammaStep S (I : Set S) := fun e he ↦ by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have hdot : braceDot e e = e := by
    rw [braceDot_apply, AddInverseSemigroup.sub_eq_add_neg,
      InverseSemigroup.mem_idempotents_iff.mp he,
      AddInverseSemigroup.neg_eq_self_of_mem_idempotents hea,
      AddInverseSemigroup.mem_idempotents_iff.mp hea,
      AddInverseSemigroup.mem_idempotents_iff.mp hea]
  exact hdot ▸ subset_addClosure_aux ⟨e, I.idempotent_mem he, e, Or.inl rfl⟩

private lemma gammaStep_add_normal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (a : S) {w : S} (hw : w ∈ gammaStep S (I : Set S)) :
    -a + w + a ∈ gammaStep S (I : Set S) := by
  have hsub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_gammaStep (I : Set S))
  have ha_id : AddInverseSemigroup.idem a ∈ gammaStep S (I : Set S) :=
    gammaStep_idempotents_subset I
      (mem_add_idempotents_iff_mem_mul_idempotents.mp (AddInverseSemigroup.idem_mem_idempotents a))
  have hcomm_mem : AddInverseSemigroup.addComm w a ∈ gammaStep S (I : Set S) :=
    subset_addClosure_aux ⟨w, gammaStep_subset_ideal hD I hw, a, Or.inr (Or.inr rfl)⟩
  have hid_eq : AddInverseSemigroup.idem (-a + w + a) =
      AddInverseSemigroup.idem a + AddInverseSemigroup.idem w := by
    rw [WeakLeftBrace.idem_add, WeakLeftBrace.idem_add, WeakLeftBrace.idem_neg, add_assoc,
      AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.idem_mem_idempotents w) (AddInverseSemigroup.idem_mem_idempotents a),
      ← add_assoc, AddInverseSemigroup.idem_add_idem]
  have heq : AddInverseSemigroup.idem a + w + AddInverseSemigroup.addComm w a = -a + w + a := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg]
    calc AddInverseSemigroup.idem a + w + (-w + -a + w + a)
      _ = (AddInverseSemigroup.idem a + (w + -w)) + (-a + w + a) := by simp only [add_assoc]
      _ = AddInverseSemigroup.idem (-a + w + a) + (-a + w + a) := by
          rw [← AddInverseSemigroup.idem_eq_add_neg, hid_eq]
      _ = -a + w + a := AddInverseSemigroup.idem_add_self _
  exact heq ▸ hsub.1 (hsub.1 ha_id hw) hcomm_mem

private lemma gammaStep_isIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) :
    ∃ J : WeakLeftBrace.Ideal S, (J : Set S) = gammaStep S (I : Set S) := by
  have hSub := isAddInverseSubsemigroup_gammaStep (I : Set S)
  have hSub' := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp hSub
  have hE : AddInverseSemigroup.idempotents S ⊆ gammaStep S (I : Set S) := fun _ he ↦
    gammaStep_idempotents_subset I (mem_add_idempotents_iff_mem_mul_idempotents.mp he)
  have hNorm := (WeakLeftBrace.StrongLeftIdeal.isAddNormalSubset_iff_conj hE hSub'.1 hSub'.2).mpr
    (gammaStep_add_normal hD I)
  have hL : dotClosure Set.univ (gammaStep S (I : Set S)) ⊆ gammaStep S (I : Set S) :=
    (dotClosure_subset_iff hSub).mpr fun s _ w hw ↦
      subset_addClosure_aux ⟨w, gammaStep_subset_ideal hD I hw, s, Or.inr (Or.inl rfl)⟩
  have hR : dotClosure (gammaStep S (I : Set S)) Set.univ ⊆ gammaStep S (I : Set S) :=
    (dotClosure_subset_iff hSub).mpr fun w hw s _ ↦
      subset_addClosure_aux ⟨w, gammaStep_subset_ideal hD I hw, s, Or.inl rfl⟩
  exact (th_prop_divorante hD hNorm).mpr ⟨hL, hR⟩

private def gammaIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : WeakLeftBrace.Ideal S) :
    WeakLeftBrace.Ideal S where
  carrier := gammaStep S (I : Set S)
  idempotents_subset' := gammaStep_idempotents_subset I
  add_mem' {_ _} ha hb := (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_gammaStep (I : Set S))).1 ha hb
  neg_mem' {_} ha := (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_gammaStep (I : Set S))).2 ha
  lambda_mem' a {_} hw := by
    obtain ⟨J, hJ⟩ := gammaStep_isIdeal hD I
    exact hJ ▸ SetLike.mem_coe.mpr (J.lambdaFun_mem a (SetLike.mem_coe.mp (hJ.symm ▸ hw)))
  add_normal' a {_} hw := gammaStep_add_normal hD I a hw
  mul_normal' a {_} hw := by
    obtain ⟨J, hJ⟩ := gammaStep_isIdeal hD I
    exact hJ ▸ SetLike.mem_coe.mpr (J.mul_conj_mem (SetLike.mem_coe.mp (hJ.symm ▸ hw)) a)

/-- The **lower annihilator series** $\Gamma_k(I)$ of an ideal $I$ in a dual weak left brace $S$,
bundled as a `WeakLeftBrace.Ideal S` (`prop_gamma`). -/
def lowerAnnIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : WeakLeftBrace.Ideal S)
    (k : ℕ) : WeakLeftBrace.Ideal S :=
  Nat.rec I (fun _ J ↦ gammaIdeal hD J) k

@[simp, grind =] theorem coe_lowerAnnIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (k : ℕ) :
    (lowerAnnIdeal hD I k : Set S) = lowerAnnSeries S (I : Set S) k := by
  induction k with
  | zero => rfl
  | succ k ih => change gammaStep S (lowerAnnIdeal hD I k : Set S) = _; rw [ih, lowerAnnSeries_succ]

@[simp, grind =] theorem mem_lowerAnnIdeal_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (k : ℕ) {a : S} :
    a ∈ lowerAnnIdeal hD I k ↔ a ∈ lowerAnnSeries S (I : Set S) k := by
  rw [← SetLike.mem_coe, coe_lowerAnnIdeal]

@[simp, grind =] theorem lowerAnnIdeal_zero {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) : lowerAnnIdeal hD I 0 = I := by rfl

@[simp, grind =] theorem lowerAnnIdeal_succ {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (k : ℕ) :
    lowerAnnIdeal hD I (k + 1) = lowerAnnIdeal hD (lowerAnnIdeal hD I k) 1 := by
  apply SetLike.coe_injective
  rw [coe_lowerAnnIdeal, coe_lowerAnnIdeal, lowerAnnSeries_succ, lowerAnnSeries_succ,
    lowerAnnSeries_zero, coe_lowerAnnIdeal]

theorem lowerAnnIdeal_one_le {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) : lowerAnnIdeal hD I 1 ≤ I := fun _ ha ↦ by
  rw [mem_lowerAnnIdeal_iff, lowerAnnSeries_succ, lowerAnnSeries_zero] at ha
  exact gammaStep_subset_ideal hD I ha

theorem lowerAnnIdeal_succ_le {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (k : ℕ) :
    lowerAnnIdeal hD I (k + 1) ≤ lowerAnnIdeal hD I k :=
  lowerAnnIdeal_succ hD I k ▸ lowerAnnIdeal_one_le hD (lowerAnnIdeal hD I k)

theorem lowerAnnIdeal_antitone {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) : Antitone (lowerAnnIdeal hD I) :=
  antitone_nat_of_succ_le (lowerAnnIdeal_succ_le hD I)

theorem lowerAnnIdeal_mono_ideal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {I J : WeakLeftBrace.Ideal S} (h : I ≤ J) (k : ℕ) :
    lowerAnnIdeal hD I k ≤ lowerAnnIdeal hD J k := fun _ ha ↦ by
  rw [mem_lowerAnnIdeal_iff] at ha ⊢; exact lowerAnnSeries_mono h k ha

private lemma idealMapQuotient_eq_idealMap {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {M N : WeakLeftBrace.Ideal S} (hMN : M ≤ N) :
    idealMapQuotient hD M N = idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD M) N := by
  ext q; obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD M q
  rw [mem_idealMapQuotient_of_le hD hMN, mem_idealMap]
  refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ ?_⟩
  have hmk := (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD M).mp hba
  have heq : b + (-b + a) = a := by
    rw [← add_assoc, ← AddInverseSemigroup.idem_eq_add_neg, hmk.1,
      AddInverseSemigroup.idem_add_self]
  exact heq ▸ N.add_mem hb (hMN hmk.2)

/-- Equivalence $(N/M \le \mathrm{Ann}(S/M)) \iff \Gamma(N) \le M$ without requiring $M \le N$
(`lemma_MN`, general form). -/
theorem lemma_MN_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (M N : WeakLeftBrace.Ideal S) :
    idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD M) N ≤
        annihilator (WeakLeftBrace.Ideal.Quotient hD M)
          (WeakLeftBrace.Ideal.Quotient.isDual hD M) ↔
      lowerAnnIdeal hD N 1 ≤ M := by
  have hSubM := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
    ⟨fun _ _ ha hb ↦ M.add_mem ha hb, fun _ ha ↦ M.neg_mem ha⟩
  constructor
  · intro h a ha
    rw [mem_lowerAnnIdeal_iff, lowerAnnSeries_succ, lowerAnnSeries_zero] at ha
    exact ((gammaStep_subset_iff hSubM).mpr fun x hx s ↦
      (mk_mem_annihilator_iff hD M).mp (h ((mem_idealMap _ _).mpr ⟨x, hx, rfl⟩)) s) ha
  · rintro h _ hy; obtain ⟨x, hx, rfl⟩ := (mem_idealMap _ _).mp hy
    exact (mk_mem_annihilator_iff hD M).mpr
      ((gammaStep_subset_iff hSubM).mp (fun z hz ↦ h hz) x hx)

/-- Lemma (`lemma_MN`): for ideals $M \le N$ of $S$,
$N/M \le \mathrm{Ann}(S/M) \iff \Gamma(N) \le M$. -/
theorem lemma_MN {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {M N : WeakLeftBrace.Ideal S}
    (hMN : M ≤ N) :
    idealMapQuotient hD M N ≤
        annihilator (WeakLeftBrace.Ideal.Quotient hD M)
          (WeakLeftBrace.Ideal.Quotient.isDual hD M) ↔
      lowerAnnIdeal hD N 1 ≤ M := by
  rw [idealMapQuotient_eq_idealMap hD hMN]; exact lemma_MN_iff hD M N

/-- Lemma (`lemma_GAMMA_somma`): for ideals $M, N$ of a dual weak brace $S$,
$\Gamma(M \sqcup N) = \Gamma(M) \sqcup \Gamma(N)$. -/
theorem lemma_GAMMA_somma {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (M N : WeakLeftBrace.Ideal S) :
    lowerAnnIdeal hD (M ⊔ N) 1 = lowerAnnIdeal hD M 1 ⊔ lowerAnnIdeal hD N 1 := by
  refine le_antisymm ?_ (sup_le (lowerAnnIdeal_mono_ideal hD le_sup_left 1)
    (lowerAnnIdeal_mono_ideal hD le_sup_right 1))
  let K := lowerAnnIdeal hD M 1 ⊔ lowerAnnIdeal hD N 1
  have hM := (lemma_MN_iff hD K M).mpr le_sup_left
  have hN := (lemma_MN_iff hD K N).mpr le_sup_right
  refine (lemma_MN_iff hD K (M ⊔ N)).mp fun q hq ↦ ?_
  obtain ⟨x, hx, rfl⟩ := (mem_idealMap _ _).mp hq
  obtain ⟨m, hm, n, hn, rfl⟩ := Set.mem_add.mp
    (WeakLeftBrace.Ideal.coe_sup_add hD M N ▸ SetLike.mem_coe.mpr hx)
  rw [(WeakLeftBrace.Ideal.Quotient.mk hD K).map_add]
  exact (annihilator _ _).add_mem (hM ((mem_idealMap _ _).mpr ⟨m, hm, rfl⟩))
    (hN ((mem_idealMap _ _).mpr ⟨n, hn, rfl⟩))

end LowerAnnihilatorSeries

/-! ### 6. Annihilator Series, Nilpotency Theorem (`teo_nilp`), and Index Characterization -/

section AnnihilatorSeriesTheorem

/-- An ascending series $\bot = I_0 \le I_1 \le \cdots \le I_k = \top$ of ideals of $S$ is an
**annihilator series** if $I_{j+1}/I_j \le \mathrm{Ann}(S/I_j)$ for all $0 \le j < k$. -/
def IsAnnihilatorSeries (S : Type*) [WeakLeftBrace S] (hD : IsDual S) (k : ℕ)
    (I : Fin (k + 1) → WeakLeftBrace.Ideal S) : Prop :=
  I 0 = ⊥ ∧ I ⟨k, Nat.lt_succ_self k⟩ = ⊤ ∧ Monotone I ∧
    ∀ j : Fin k,
      idealMapQuotient hD (I j.castSucc) (I j.succ) ≤
        annihilator (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
          (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc))

theorem isAnnihilatorSeries_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) (k : ℕ)
    (I : Fin (k + 1) → WeakLeftBrace.Ideal S) :
    IsAnnihilatorSeries S hD k I =
      (I 0 = ⊥ ∧ I ⟨k, Nat.lt_succ_self k⟩ = ⊤ ∧ Monotone I ∧
        ∀ j : Fin k, idealMapQuotient hD (I j.castSucc) (I j.succ) ≤
          annihilator (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
            (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc))) := by rfl

@[simp, grind =] theorem isAnnihilatorSeries_iff (S : Type*) [WeakLeftBrace S] (hD : IsDual S)
    (k : ℕ) (I : Fin (k + 1) → WeakLeftBrace.Ideal S) :
    IsAnnihilatorSeries S hD k I ↔
      I 0 = ⊥ ∧ I ⟨k, Nat.lt_succ_self k⟩ = ⊤ ∧ Monotone I ∧
        ∀ j : Fin k, idealMapQuotient hD (I j.castSucc) (I j.succ) ≤
          annihilator (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
            (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc)) := by rfl

/-- Theorem (`teo_nilp`): in any annihilator series $E(S) = I_0 \le \cdots \le I_k = S$,
$\Gamma_{k-j}(S) \le I_j \le \mathrm{Ann}_j(S)$ for all $0 \le j \le k$. -/
theorem teo_nilp {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {k : ℕ}
    {I : Fin (k + 1) → WeakLeftBrace.Ideal S} (hI : IsAnnihilatorSeries S hD k I) :
    ∀ j : Fin (k + 1), lowerAnnIdeal hD ⊤ (k - j.val) ≤ I j ∧ I j ≤ upperAnnSeries S hD j.val := by
  obtain ⟨hI0, hIk, hImono, hIann⟩ := (isAnnihilatorSeries_iff S hD k I).mp hI
  have hlower : ∀ i : ℕ, (hi : i ≤ k) →
      lowerAnnIdeal hD ⊤ i ≤ I ⟨k - i, Nat.lt_succ_of_le (Nat.sub_le k i)⟩ := by
    intro i hi; induction i with
    | zero =>
      rw [lowerAnnIdeal_zero]
      have hidx : (⟨k - 0, Nat.lt_succ_of_le (Nat.sub_le k 0)⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.sub_zero k)
      exact (hidx ▸ hIk).ge
    | succ i ih =>
      let j : Fin k := ⟨k - (i + 1), by omega⟩
      have hsucc : I ⟨k - i, Nat.lt_succ_of_le (Nat.sub_le k i)⟩ = I j.succ := by
        congr 1; ext; dsimp [j]; omega
      rw [lowerAnnIdeal_succ]
      exact (lowerAnnIdeal_mono_ideal hD (hsucc ▸ ih (Nat.le_of_succ_le hi)) 1).trans
        ((lemma_MN hD (hImono (Fin.castSucc_le_succ j))).mp (hIann j))
  have hupper : ∀ m : ℕ, (hm : m ≤ k) →
      I ⟨m, Nat.lt_succ_of_le hm⟩ ≤ upperAnnSeries S hD m := by
    intro m hm; induction m with
    | zero =>
      rw [upperAnnSeries_zero]
      exact (show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 from rfl) ▸ hI0.le
    | succ m ih =>
      let j : Fin k := ⟨m, by omega⟩
      have hmn := (lemma_MN hD (hImono (Fin.castSucc_le_succ j))).mp (hIann j)
      have hsum : lowerAnnIdeal hD (I j.succ ⊔ upperAnnSeries S hD m) 1 ≤
          upperAnnSeries S hD m := by
        rw [lemma_GAMMA_somma]
        exact sup_le (hmn.trans (ih (Nat.le_of_succ_le hm)))
          (lowerAnnIdeal_one_le hD (upperAnnSeries S hD m))
      have hq := (lemma_MN hD (le_sup_right : upperAnnSeries S hD m ≤
        I j.succ ⊔ upperAnnSeries S hD m)).mpr hsum
      have hstep : I j.succ ≤ upperAnnSeries S hD (m + 1) := fun a ha ↦ by
        rw [upperAnnSeries_succ, mem_idealComap]
        exact hq ((mem_idealMapQuotient_of_le hD le_sup_right a).mpr
          ((le_sup_left : I j.succ ≤ I j.succ ⊔ upperAnnSeries S hD m) ha))
      exact (show (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = j.succ from rfl) ▸ hstep
  intro j
  have hj_eq : (⟨k - (k - j.val), Nat.lt_succ_of_le (Nat.sub_le k (k - j.val))⟩ :
      Fin (k + 1)) = j := by ext; dsimp; have : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt; omega
  exact ⟨(hlower (k - j.val) (Nat.sub_le k j.val)).trans_eq (congrArg I hj_eq),
    (Fin.ext rfl : (⟨j.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp j.isLt)⟩ : Fin (k + 1)) = j) ▸
      hupper j.val (Nat.lt_succ_iff.mp j.isLt)⟩

/-- Every terminating upper annihilator series $\mathrm{Ann}_k(S) = \top$ is an annihilator
series of length $k$. -/
theorem upperAnnSeries_isAnnihilatorSeries {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {k : ℕ} (hk : upperAnnSeries S hD k = ⊤) :
    IsAnnihilatorSeries S hD k (fun i ↦ upperAnnSeries S hD i.val) :=
  ⟨upperAnnSeries_zero (S := S) hD, hk, fun _ _ hij ↦ upperAnnSeries_mono hD hij,
    fun j ↦ (Fin.val_succ j ▸ map_upperAnnSeries_succ hD j.val).le⟩

/-- Equivalence between admitting an annihilator series and `IsAnnihilatorNilpotent`. -/
theorem exists_isAnnihilatorSeries_iff (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    (∃ (k : ℕ) (I : Fin (k + 1) → WeakLeftBrace.Ideal S), IsAnnihilatorSeries S hD k I) ↔
      IsAnnihilatorNilpotent S hD :=
  ⟨fun ⟨k, _, hI⟩ ↦ (isAnnihilatorNilpotent_iff S hD).mpr
      ⟨k, top_le_iff.mp (hI.2.1 ▸ (teo_nilp hD hI ⟨k, Nat.lt_succ_self k⟩).2)⟩,
    fun hN ↦ let ⟨k, hk⟩ := (isAnnihilatorNilpotent_iff S hD).mp hN
      ⟨k, _, upperAnnSeries_isAnnihilatorSeries hD hk⟩⟩

/-- Adjunction between the lower and upper annihilator series. -/
theorem lowerAnnIdeal_succ_le_upperAnnSeries_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (i m : ℕ) :
    lowerAnnIdeal hD ⊤ (i + 1) ≤ upperAnnSeries S hD m ↔
      lowerAnnIdeal hD ⊤ i ≤ upperAnnSeries S hD (m + 1) := by
  rw [lowerAnnIdeal_succ, ← lemma_MN_iff hD (upperAnnSeries S hD m) (lowerAnnIdeal hD ⊤ i),
    upperAnnSeries_succ]
  refine ⟨fun h a ha ↦ (mem_idealComap _ _).mpr (h ((mem_idealMap _ _).mpr ⟨a, ha, rfl⟩)),
    fun h q hq ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := (mem_idealMap _ _).mp hq
  exact (mem_idealComap _ _).mp (h ha)

/-- Iterated adjunction: $\Gamma_i(S) \le \mathrm{Ann}_m(S) \iff \top \le \mathrm{Ann}_{m+i}(S)$. -/
theorem lowerAnnIdeal_le_upperAnnSeries_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (i m : ℕ) :
    lowerAnnIdeal hD ⊤ i ≤ upperAnnSeries S hD m ↔ ⊤ ≤ upperAnnSeries S hD (m + i) := by
  induction i generalizing m with
  | zero => rw [lowerAnnIdeal_zero, Nat.add_zero]
  | succ i ih =>
    rw [lowerAnnIdeal_succ_le_upperAnnSeries_iff, ih, Nat.add_right_comm m 1 i, Nat.add_assoc]

/-- Index-wise equivalence $\Gamma_c(S) = E(S) \iff \mathrm{Ann}_c(S) = S$. -/
theorem lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (c : ℕ) :
    lowerAnnIdeal hD ⊤ c = ⊥ ↔ upperAnnSeries S hD c = ⊤ := by
  rw [← le_bot_iff, ← upperAnnSeries_zero (S := S) hD, lowerAnnIdeal_le_upperAnnSeries_iff,
    Nat.zero_add, top_le_iff]

/-- Equivalence between `IsAnnihilatorNilpotent S hD` and termination of `lowerAnnIdeal`. -/
theorem isAnnihilatorNilpotent_iff_lowerAnnIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    IsAnnihilatorNilpotent S hD ↔ ∃ c : ℕ, lowerAnnIdeal hD ⊤ c = ⊥ :=
  (isAnnihilatorNilpotent_iff S hD).trans
    (exists_congr fun c ↦ (lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top hD c).symm)

/-- Resolution of the 1-off indexing convention for `annihilatorNilpotencyIndex` on any
annihilator-nilpotent dual weak left brace $S$. -/
theorem annihilatorNilpotencyIndex_eq_sInf_lowerAnnIdeal_succ {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (hN : IsAnnihilatorNilpotent S hD) :
    sInf {c : ℕ | lowerAnnIdeal hD ⊤ (c + 1) = ⊥ ∧ upperAnnSeries S hD c = ⊤} =
        annihilatorNilpotencyIndex S hD ∧
      annihilatorNilpotencyIndex S hD = sInf {c : ℕ | lowerAnnIdeal hD ⊤ c = ⊥} ∧
      lowerAnnIdeal hD ⊤ (annihilatorNilpotencyIndex S hD) = ⊥ ∧
      lowerAnnIdeal hD ⊤ (annihilatorNilpotencyIndex S hD + 1) = ⊥ := by
  have h1 : {c : ℕ | lowerAnnIdeal hD ⊤ (c + 1) = ⊥ ∧ upperAnnSeries S hD c = ⊤} =
      {c : ℕ | upperAnnSeries S hD c = ⊤} := by
    ext c; exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_bot_iff.mp ((lowerAnnIdeal_succ_le hD ⊤ c).trans
      ((lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top hD c).mpr h).le), h⟩⟩
  have h2 : {c : ℕ | upperAnnSeries S hD c = ⊤} = {c : ℕ | lowerAnnIdeal hD ⊤ c = ⊥} := by
    ext c; exact (lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top hD c).symm
  have hbot : lowerAnnIdeal hD ⊤ (annihilatorNilpotencyIndex S hD) = ⊥ :=
    (lowerAnnIdeal_eq_bot_iff_upperAnnSeries_eq_top hD _).mpr
      (upperAnnSeries_annihilatorNilpotencyIndex hD hN)
  have hbot_succ : lowerAnnIdeal hD ⊤ (annihilatorNilpotencyIndex S hD + 1) = ⊥ :=
    le_bot_iff.mp ((lowerAnnIdeal_succ_le hD ⊤ _).trans hbot.le)
  refine ⟨?_, ?_, hbot, hbot_succ⟩
  · rw [annihilatorNilpotencyIndex_def]; exact congrArg sInf h1
  · rw [annihilatorNilpotencyIndex_def]; exact congrArg sInf h2

end AnnihilatorSeriesTheorem

/-! ### 7. Strong Semilattices: Criterion, Dihedral Counterexample, and Sharp Repairs -/

section StrongSemilatticeNilpotency

open WeakLeftBrace (StrongSemilattice)

private lemma add_of_le_left' {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : α ≤ β)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨β, b⟩ = ⟨α, a + ℬ.map h b⟩ :=
  StrongSemilattice.ext (inf_eq_left.mpr h) <| (by rintro _ rfl _ _; rw [ℬ.map_refl] :
    ∀ {γ} (heq : γ = α) (h₁ : γ ≤ α) (h₂ : γ ≤ β),
      HEq (ℬ.map h₁ a + ℬ.map h₂ b) (a + ℬ.map h b)) (inf_eq_left.mpr h) inf_le_left inf_le_right

private lemma mul_of_le_left'' {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : α ≤ β)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨β, b⟩ = ⟨α, a * ℬ.map h b⟩ :=
  StrongSemilattice.ext (inf_eq_left.mpr h) <| (by rintro _ rfl _ _; rw [ℬ.map_refl] :
    ∀ {γ} (heq : γ = α) (h₁ : γ ≤ α) (h₂ : γ ≤ β),
      HEq (ℬ.map h₁ a * ℬ.map h₂ b) (a * ℬ.map h b)) (inf_eq_left.mpr h) inf_le_left inf_le_right

private lemma addComm_mem_ideal_iff' {A : Type*} [SkewLeftBrace A] (I : SkewLeftBrace.Ideal A)
    (a b : A) : AddInverseSemigroup.addComm a b ∈ I ↔ a + b - a - b ∈ I := by
  have heq1 : a + b - a - b = (a + b) + AddInverseSemigroup.addComm a b + -(a + b) := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
      _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]; symm; simp only [add_assoc]
    rw [← add_assoc a b (-(a + b)), add_neg_cancel, add_zero]
  have heq2 : AddInverseSemigroup.addComm a b = -(a + b) + (a + b - a - b) + -(-(a + b)) := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg, _root_.neg_neg,
      _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]; symm; simp only [add_assoc]
    rw [← add_assoc a b, ← add_assoc (-(a + b)) (a + b), neg_add_cancel, zero_add]
  exact ⟨fun h ↦ heq1 ▸ I.add_conj_mem h (a + b), fun h ↦ heq2 ▸ I.add_conj_mem h (-(a + b))⟩

private lemma sub_of_le {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : β ≤ α)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) - ⟨β, b⟩ = ⟨β, ℬ.map h a - b⟩ := by
  rw [AddInverseSemigroup.sub_eq_add_neg, StrongSemilattice.neg_mk, StrongSemilattice.add_of_le h,
    ← _root_.sub_eq_add_neg]

private lemma sub_of_le_left {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : α ≤ β)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) - ⟨β, b⟩ = ⟨α, a - ℬ.map h b⟩ := by
  rw [AddInverseSemigroup.sub_eq_add_neg, StrongSemilattice.neg_mk, add_of_le_left' ℬ h,
    _root_.map_neg, ← _root_.sub_eq_add_neg]

private lemma braceDot_of_le {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : β ≤ α)
    (a : B α) (b : B β) :
    braceDot (⟨α, a⟩ : StrongSemilattice ℬ) ⟨β, b⟩ = ⟨β, SkewLeftBrace.star (ℬ.map h a) b⟩ := by
  rw [braceDot_apply, StrongSemilattice.neg_mk, StrongSemilattice.mul_of_le h,
    StrongSemilattice.add_of_le h, sub_of_le ℬ le_rfl, ℬ.map_refl, _root_.map_neg,
    SkewLeftBrace.star_apply]

private lemma braceDot_of_le_left {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : β ≤ α)
    (a : B α) (b : B β) :
    braceDot (⟨β, b⟩ : StrongSemilattice ℬ) ⟨α, a⟩ = ⟨β, SkewLeftBrace.star b (ℬ.map h a)⟩ := by
  rw [braceDot_apply, StrongSemilattice.neg_mk, mul_of_le_left'' ℬ h,
    StrongSemilattice.mk_add_mk, sub_of_le_left ℬ h, SkewLeftBrace.star_apply]

private lemma addComm_mk {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α γ : Y}
    (a : B α) (b : B γ) :
    AddInverseSemigroup.addComm (⟨α, a⟩ : StrongSemilattice ℬ) ⟨γ, b⟩ =
      ⟨α ⊓ γ, AddInverseSemigroup.addComm (ℬ.map inf_le_left a) (ℬ.map inf_le_right b)⟩ := by
  rw [AddInverseSemigroup.addComm_def,
    add_assoc _ (⟨α, a⟩ : StrongSemilattice ℬ) (⟨γ, b⟩ : StrongSemilattice ℬ)]
  have h1 : -(⟨α, a⟩ : StrongSemilattice ℬ) - ⟨γ, b⟩ =
      ⟨α ⊓ γ, -(ℬ.map inf_le_left a) - ℬ.map inf_le_right b⟩ := StrongSemilattice.ext rfl
    (heq_of_eq (by rw [StrongSemilattice.sub_val, StrongSemilattice.neg_val,
      _root_.map_neg, _root_.sub_eq_add_neg]))
  have h2 : (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨γ, b⟩ =
      ⟨α ⊓ γ, ℬ.map inf_le_left a + ℬ.map inf_le_right b⟩ := rfl
  rw [h1, h2, StrongSemilattice.mk_add_mk, ← add_assoc, ← AddInverseSemigroup.addComm_def]

private lemma addComm_of_le {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : β ≤ α)
    (a : B α) (b : B β) :
    AddInverseSemigroup.addComm (⟨α, a⟩ : StrongSemilattice ℬ) ⟨β, b⟩ =
      ⟨β, AddInverseSemigroup.addComm (ℬ.map h a) b⟩ := by
  rw [AddInverseSemigroup.addComm_def,
    add_assoc _ (⟨α, a⟩ : StrongSemilattice ℬ) (⟨β, b⟩ : StrongSemilattice ℬ),
    StrongSemilattice.neg_mk, sub_of_le ℬ h, StrongSemilattice.add_of_le h,
    StrongSemilattice.mk_add_mk, _root_.map_neg, ← add_assoc, ← AddInverseSemigroup.addComm_def]

private lemma skewBraceHom_map_addComm {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (a b : A) :
    f (AddInverseSemigroup.addComm a b) = AddInverseSemigroup.addComm (f a) (f b) :=
  AddInverseSemigroup.map_addComm f.toAddMonoidHom.toAddHom a b

/-- Elementwise characterization of `upperAnnSeries (StrongSemilattice ℬ) _ k`. -/
theorem mem_upperAnnSeries_strongSemilattice_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {k : ℕ} {α : Y} {a : B α} :
    (⟨α, a⟩ : StrongSemilattice ℬ) ∈
        upperAnnSeries (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) k ↔
      ∀ ⦃β : Y⦄ (h : β ≤ α), ℬ.map h a ∈ SkewLeftBrace.upperCentralSeries (B β) k := by
  induction k generalizing α a with
  | zero =>
    rw [upperAnnSeries_zero, WeakLeftBrace.Ideal.mem_bot, StrongSemilattice.mem_idempotents_iff,
      SkewLeftBrace.one_eq_zero]
    simp only [SkewLeftBrace.upperCentralSeries_zero, SkewLeftBrace.Ideal.mem_bot]
    exact ⟨fun ha β h ↦ ha ▸ map_zero (ℬ.map h), fun h ↦ by
      have h0 := h le_rfl; rwa [ℬ.map_refl] at h0⟩
  | succ k ih =>
    rw [mem_upperAnnSeries_succ_iff]
    constructor
    · intro h β hle; rw [SkewLeftBrace.mem_upperCentralSeries_succ_iff]
      refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
      · have hd := (h ⟨β, b⟩).1; rw [braceDot_of_le ℬ hle] at hd
        have hm := ih.mp hd le_rfl; rwa [ℬ.map_refl] at hm
      · have hd := (h ⟨β, b⟩).2.1; rw [braceDot_of_le_left ℬ hle] at hd
        have hm := ih.mp hd le_rfl; rwa [ℬ.map_refl] at hm
      · have hc := (h ⟨β, b⟩).2.2; rw [addComm_of_le ℬ hle] at hc
        have hm := ih.mp hc le_rfl; rw [ℬ.map_refl] at hm
        exact (addComm_mem_ideal_iff' _ _ _).mp hm
    · intro h ⟨γ, b⟩; refine ⟨?_, ?_, ?_⟩
      · rw [StrongSemilattice.braceDot_mk]; refine ih.mpr fun δ hδ ↦ ?_
        simp only [SkewLeftBraceHom.map_star, ℬ.map_comp]
        exact (SkewLeftBrace.mem_upperCentralSeries_succ_iff.mp
          (h (hδ.trans inf_le_left))).1 (ℬ.map (hδ.trans inf_le_right) b)
      · rw [StrongSemilattice.braceDot_mk]; refine ih.mpr fun δ hδ ↦ ?_
        simp only [SkewLeftBraceHom.map_star, ℬ.map_comp]
        exact (SkewLeftBrace.mem_upperCentralSeries_succ_iff.mp
          (h (hδ.trans inf_le_right))).2.1 (ℬ.map (hδ.trans inf_le_left) b)
      · rw [addComm_mk]; refine ih.mpr fun δ hδ ↦ ?_
        simp only [skewBraceHom_map_addComm, ℬ.map_comp, addComm_mem_ideal_iff']
        exact (SkewLeftBrace.mem_upperCentralSeries_succ_iff.mp
          (h (hδ.trans inf_le_left))).2.2 (ℬ.map (hδ.trans inf_le_right) b)

/-- Forward direction: if `StrongSemilattice ℬ` is annihilator nilpotent of index $n$, then
every fiber `B α` is centrally nilpotent of index at most $n$. -/
theorem annihilator_nilp_balpha_forward {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hN : IsAnnihilatorNilpotent (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ)) :
    ∀ α : Y, SkewLeftBrace.IsCentrallyNilpotent (B α) ∧
      centralNilpotencyIndex (B α) ≤
        annihilatorNilpotencyIndex (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) := by
  intro α; let n := annihilatorNilpotencyIndex (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ)
  have htop : SkewLeftBrace.upperCentralSeries (B α) n = ⊤ := eq_top_iff.mpr fun a _ ↦ by
    have hm := (mem_upperAnnSeries_strongSemilattice_iff ℬ).mp
      ((upperAnnSeries_annihilatorNilpotencyIndex _ hN) ▸
        WeakLeftBrace.Ideal.mem_top (⟨α, a⟩ : StrongSemilattice ℬ)) le_rfl
    rwa [ℬ.map_refl] at hm
  rw [centralNilpotencyIndex_def]; exact ⟨⟨n, htop⟩, Nat.sInf_le htop⟩

/-- Trivial skew left brace fiber $B_n = \mathrm{Trivial}(D_{2^{n+1}})$ over $n \in \mathbb{N}$. -/
abbrev DihedralBraceFiber (n : ℕ) : Type :=
  TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1))))

private def dihedralCastMulHom {n m : ℕ} (h : m ≤ n) :
    DihedralGroup (2 ^ (n + 1)) →* DihedralGroup (2 ^ (m + 1)) where
  toFun
    | DihedralGroup.r i =>
      DihedralGroup.r (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.succ_le_succ h)) _ i)
    | DihedralGroup.sr i =>
      DihedralGroup.sr (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.succ_le_succ h)) _ i)
  map_one' := by change DihedralGroup.r (ZMod.castHom _ _ 0) = DihedralGroup.r 0; rw [map_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, map_add, map_sub]

private def dihedralBraceHom {n m : ℕ} (h : m ≤ n) :
    SkewLeftBraceHom (DihedralBraceFiber n) (DihedralBraceFiber m) where
  toFun x := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (dihedralCastMulHom h x.toAdd.toMul))
  map_zero' := TrivialSkewLeftBrace.ext (Additive.toMul.injective (dihedralCastMulHom h).map_one)
  map_add' x y := TrivialSkewLeftBrace.ext
    (Additive.toMul.injective ((dihedralCastMulHom h).map_mul x.toAdd.toMul y.toAdd.toMul))
  map_one' := TrivialSkewLeftBrace.ext (Additive.toMul.injective (dihedralCastMulHom h).map_one)
  map_mul' x y := TrivialSkewLeftBrace.ext
    (Additive.toMul.injective ((dihedralCastMulHom h).map_mul x.toAdd.toMul y.toAdd.toMul))

/-- Strong semilattice bundle over $\mathbb{N}$ with fibers `DihedralBraceFiber n`. -/
def dihedralBundle : StrongSemilatticeBundle ℕ DihedralBraceFiber where
  map {_ _} h := dihedralBraceHom h
  map_refl n x := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    change dihedralCastMulHom (le_refl n) x.toAdd.toMul = x.toAdd.toMul
    rcases hx : Additive.toMul x.toAdd with i | i <;>
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective i <;>
      simp only [dihedralCastMulHom, MonoidHom.coe_mk, OneHom.coe_mk, map_intCast]
  map_comp {n m k} h₁ h₂ x := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    change dihedralCastMulHom h₂ (dihedralCastMulHom h₁ x.toAdd.toMul) =
      dihedralCastMulHom (h₂.trans h₁) x.toAdd.toMul
    rcases hx : Additive.toMul x.toAdd with i | i <;>
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective i <;>
      simp only [dihedralCastMulHom, MonoidHom.coe_mk, OneHom.coe_mk, map_intCast]

private lemma trivialSkewLeftBrace_mem_upperCentralSeries_iff {G : Type*} [Group G] (k : ℕ)
    (x : TrivialSkewLeftBrace (Additive G)) :
    x ∈ SkewLeftBrace.upperCentralSeries (TrivialSkewLeftBrace (Additive G)) k ↔
      x.toAdd.toMul ∈ Subgroup.upperCentralSeries G k := by
  have hcomm_eq : ∀ a b : TrivialSkewLeftBrace (Additive G),
      (a + b - a - b).toAdd.toMul = ⁅a.toAdd.toMul, b.toAdd.toMul⁆ := fun a b ↦ by
    rw [commutatorElement_def, _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]
    simp only [TrivialSkewLeftBrace.toAdd_add, TrivialSkewLeftBrace.toAdd_neg,
      _root_.toMul_add, _root_.toMul_neg]
  induction k generalizing x with
  | zero =>
    rw [SkewLeftBrace.upperCentralSeries_zero, SkewLeftBrace.Ideal.mem_bot,
      Subgroup.upperCentralSeries_zero, Subgroup.mem_bot, TrivialSkewLeftBrace.ext_iff,
      TrivialSkewLeftBrace.toAdd_zero]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Additive.toMul.injective h⟩
  | succ k ih =>
    rw [SkewLeftBrace.mem_upperCentralSeries_succ_iff, Subgroup.mem_upperCentralSeries_succ_iff]
    refine ⟨fun h y ↦ ?_, fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · have hy := (ih _).mp (h.2.2 (TrivialSkewLeftBrace.ofAdd (Additive.ofMul y)))
      rwa [hcomm_eq] at hy
    · rw [SkewLeftBrace.isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial]
      exact zero_mem _
    · rw [SkewLeftBrace.isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial]
      exact zero_mem _
    · exact (ih _).mpr (by rw [hcomm_eq]; exact h y.toAdd.toMul)

private lemma centralNilpotencyIndex_trivial_eq_nilpotencyClass (G : Type*) [Group G]
    [Group.IsNilpotent G] :
    centralNilpotencyIndex (TrivialSkewLeftBrace (Additive G)) = Group.nilpotencyClass G := by
  have hiff : ∀ n : ℕ, SkewLeftBrace.upperCentralSeries (TrivialSkewLeftBrace (Additive G)) n = ⊤ ↔
      Subgroup.upperCentralSeries G n = ⊤ := fun n ↦ by
    rw [eq_top_iff, eq_top_iff]
    exact ⟨fun h g _ ↦ (trivialSkewLeftBrace_mem_upperCentralSeries_iff n _).mp
        (h (SkewLeftBrace.Ideal.mem_top (TrivialSkewLeftBrace.ofAdd (Additive.ofMul g)))),
      fun h x _ ↦ (trivialSkewLeftBrace_mem_upperCentralSeries_iff n x).mpr
        (h (Subgroup.mem_top x.toAdd.toMul))⟩
  have hcent : SkewLeftBrace.IsCentrallyNilpotent (TrivialSkewLeftBrace (Additive G)) := by
    obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent (G := G); exact ⟨n, (hiff n).mpr hn⟩
  refine le_antisymm ?_
    (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp
      ((hiff _).mp (upperCentralSeries_centralNilpotencyIndex hcent)))
  rw [centralNilpotencyIndex_def]
  exact Nat.sInf_le ((hiff _).mpr Subgroup.upperCentralSeries_nilpotencyClass)

private lemma dihedral_comm_sr0 (m : ℕ) (i : ZMod m) :
    ⁅DihedralGroup.r i, DihedralGroup.sr (0 : ZMod m)⁆ = DihedralGroup.r (2 * i) := by
  rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
    DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  congr 1; ring

private lemma dihedral_r_pow_two_mem_lcs (m k : ℕ) :
    DihedralGroup.r ((2 ^ k : ℕ) : ZMod m) ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (DihedralGroup m)) k := by
  induction k with
  | zero => exact Subgroup.mem_top _
  | succ k ih =>
    have hcomm : ⁅DihedralGroup.r ((2 ^ k : ℕ) : ZMod m), DihedralGroup.sr (0 : ZMod m)⁆ =
        DihedralGroup.r ((2 ^ (k + 1) : ℕ) : ZMod m) := by
      rw [dihedral_comm_sr0]; congr 1; push_cast; rw [pow_succ']
    exact hcomm ▸ Subgroup.lowerCentralSeries_isDescendingCentralSeries.2 _ _ ih _

private lemma dihedral_isNilpotent_and_class_gt (n : ℕ) :
    Group.IsNilpotent (DihedralGroup (2 ^ (n + 1))) ∧
      n < Group.nilpotencyClass (DihedralGroup (2 ^ (n + 1))) := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have hcard : Nat.card (DihedralGroup (2 ^ (n + 1))) = 2 ^ (n + 2) := by
    rw [DihedralGroup.nat_card]; ring
  have hnil : Group.IsNilpotent (DihedralGroup (2 ^ (n + 1))) :=
    (IsPGroup.of_card hcard).isNilpotent
  refine ⟨hnil, Nat.lt_of_not_ge fun hle ↦ ?_⟩
  have hmem := (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle) ▸
    dihedral_r_pow_two_mem_lcs (2 ^ (n + 1)) n
  rw [Subgroup.mem_bot, ← DihedralGroup.r_zero, DihedralGroup.r.injEq,
    ZMod.natCast_eq_zero_iff] at hmem
  have hpos : 0 < 2 ^ n := by positivity
  exact Nat.not_dvd_of_pos_of_lt hpos (by
    calc 2 ^ n < 2 ^ n + 2 ^ n := Nat.lt_add_of_pos_left hpos
      _ = 2 ^ (n + 1) := by ring) hmem

/-- Infinite-semilattice counterexample: on `dihedralBundle` over $\mathbb{N}$, every fiber is
centrally nilpotent of index $k_n > n$, yet `{k n | n : ℕ}` has no maximum and
`StrongSemilattice dihedralBundle` is not annihilator nilpotent. -/
theorem annihilator_nilp_balpha_infinite_counterexample :
    let k : ℕ → ℕ := fun n ↦ centralNilpotencyIndex (DihedralBraceFiber n)
    (∀ n : ℕ, SkewLeftBrace.IsCentrallyNilpotent (DihedralBraceFiber n) ∧ n < k n) ∧
      (¬ ∃ m ∈ Set.range k, ∀ x ∈ Set.range k, x ≤ m) ∧
      ¬ BddAbove (Set.range k) ∧
      ¬ IsAnnihilatorNilpotent (StrongSemilattice dihedralBundle)
        (StrongSemilattice.isDual dihedralBundle) := by
  intro k
  have hk_prop : ∀ n : ℕ, SkewLeftBrace.IsCentrallyNilpotent (DihedralBraceFiber n) ∧ n < k n := by
    intro n; obtain ⟨hnil, hgt⟩ := dihedral_isNilpotent_and_class_gt n
    obtain ⟨m, hm⟩ := Group.IsNilpotent.nilpotent (G := DihedralGroup (2 ^ (n + 1)))
    exact ⟨⟨m, eq_top_iff.mpr fun x _ ↦
        (trivialSkewLeftBrace_mem_upperCentralSeries_iff m x).mpr (hm ▸ Subgroup.mem_top _)⟩,
      hgt.trans_eq (centralNilpotencyIndex_trivial_eq_nilpotencyClass _).symm⟩
  have hnbdd : ¬ BddAbove (Set.range k) := fun ⟨M, hM⟩ ↦
    Nat.lt_irrefl M (lt_of_lt_of_le (hk_prop M).2 (hM ⟨M, rfl⟩))
  exact ⟨hk_prop, fun ⟨m, _, hm⟩ ↦ hnbdd ⟨m, fun _ hx ↦ hm _ hx⟩, hnbdd, fun hN ↦
    hnbdd ⟨annihilatorNilpotencyIndex (StrongSemilattice dihedralBundle) _, by
      rintro _ ⟨n, rfl⟩; exact (annihilator_nilp_balpha_forward dihedralBundle hN n).2⟩⟩

/-- Sharp bounded repair for strong semilattices: when $Y$ is nonempty, every fiber $B_\alpha$ is
centrally nilpotent of index $k_\alpha$, and $\{k_\alpha \mid \alpha \in Y\}$ is bounded above,
`StrongSemilattice ℬ` is annihilator nilpotent of index $\sup_{\alpha \in Y} k_\alpha$. -/
theorem annihilator_nilp_balpha_converse_of_bddAbove {Y : Type*} [SemilatticeInf Y] [Nonempty Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hcent : ∀ α : Y, SkewLeftBrace.IsCentrallyNilpotent (B α))
    (hbdd : BddAbove (Set.range fun α : Y ↦ centralNilpotencyIndex (B α))) :
    IsAnnihilatorNilpotent (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) ∧
      annihilatorNilpotencyIndex (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) =
        sSup (Set.range fun α : Y ↦ centralNilpotencyIndex (B α)) := by
  let k : Y → ℕ := fun α ↦ centralNilpotencyIndex (B α)
  let N := sSup (Set.range k)
  have htop : upperAnnSeries (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) N = ⊤ := by
    rw [eq_top_iff]; rintro ⟨α, a⟩ _; rw [mem_upperAnnSeries_strongSemilattice_iff]
    intro β _
    exact ((upperCentralSeries_eq_top_iff_centralNilpotencyIndex_le (hcent β)).mpr
      (le_csSup hbdd ⟨β, rfl⟩)) ▸ SkewLeftBrace.Ideal.mem_top _
  have hnilp : IsAnnihilatorNilpotent (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) :=
    (isAnnihilatorNilpotent_iff _ _).mpr ⟨N, htop⟩
  refine ⟨hnilp, le_antisymm (annihilatorNilpotencyIndex_le_of_eq_top _ htop)
    (csSup_le (Set.range_nonempty k) ?_)⟩
  rintro _ ⟨α, rfl⟩; exact (annihilator_nilp_balpha_forward ℬ hnilp α).2

/-- Sharp finite repair for strong semilattices: when $Y$ is finite and nonempty and every fiber
$B_\alpha$ is centrally nilpotent of index $k_\alpha$, `StrongSemilattice ℬ` is annihilator
nilpotent of index $\sup_{\alpha \in Y} k_\alpha$. -/
theorem annihilator_nilp_balpha_of_finite {Y : Type*} [SemilatticeInf Y] [Finite Y] [Nonempty Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hcent : ∀ α : Y, SkewLeftBrace.IsCentrallyNilpotent (B α)) :
    IsAnnihilatorNilpotent (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) ∧
      annihilatorNilpotencyIndex (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) =
        sSup (Set.range fun α : Y ↦ centralNilpotencyIndex (B α)) :=
  annihilator_nilp_balpha_converse_of_bddAbove ℬ hcent
    ((Set.finite_range fun α : Y ↦ centralNilpotencyIndex (B α)).bddAbove)

private lemma dihedral4_comm_mem_r_two_mul (x y : DihedralGroup 4) :
    ∃ k : ZMod 4, ⁅x, y⁆ = DihedralGroup.r (2 * k) := by
  rcases x with i | i <;> rcases y with j | j
  · refine ⟨0, ?_⟩
    simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    congr 1; ring
  · refine ⟨i, ?_⟩
    simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1; ring
  · refine ⟨-j, ?_⟩
    simp only [commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_r, DihedralGroup.r_mul_r, DihedralGroup.sr_mul_sr]
    congr 1; ring
  · refine ⟨j - i, ?_⟩
    simp only [commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr]
    congr 1; ring

private lemma dihedral4_r_two_mul_comm (k : ZMod 4) (z : DihedralGroup 4) :
    ⁅DihedralGroup.r (2 * k), z⁆ = 1 := by
  rcases z with j | j
  · simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    rw [← DihedralGroup.r_zero]; congr 1; ring
  · simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    rw [← DihedralGroup.r_zero]; congr 1
    have h4 : (4 : ZMod 4) = 0 := rfl
    calc (j - (j - 2 * k + -(2 * k))) = (4 : ZMod 4) * k := by ring
      _ = 0 := by rw [h4, zero_mul]

private lemma dihedral4_upperCentralSeries_two :
    Subgroup.upperCentralSeries (DihedralGroup 4) 2 = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro y
  rw [Subgroup.mem_upperCentralSeries_succ_iff]; intro z
  obtain ⟨k, hk⟩ := dihedral4_comm_mem_r_two_mul x y
  rw [hk, dihedral4_r_two_mul_comm]; exact Subgroup.mem_bot.mpr rfl

/-- Unconditional non-degenerate witness for `IsAnnihilatorSeries`, `teo_nilp`,
`annihilatorNilpotencyIndex_eq_sInf_lowerAnnIdeal_succ`, and `annihilator_nilp_balpha_of_finite`:
the 2-fiber strong semilattice `StrongSemilattice (StrongSemilatticeBundle.const Bool
(DihedralBraceFiber 1))` is a non-abelian, non-skew dual weak brace of annihilator nilpotency
index $2$ whose upper annihilator series furnishes a concrete annihilator series of length $2$. -/
theorem exists_nontrivial_isAnnihilatorSeries_witness :
    let ℬ := StrongSemilatticeBundle.const Bool (DihedralBraceFiber 1)
    let S := StrongSemilattice ℬ
    let hD := StrongSemilattice.isDual ℬ
    Nontrivial S ∧
      (∃ e₁ e₂ : S, e₁ ≠ e₂ ∧
        e₁ ∈ InverseSemigroup.idempotents S ∧ e₂ ∈ InverseSemigroup.idempotents S) ∧
      (∃ a b : S, a + b ≠ b + a) ∧
      IsAnnihilatorSeries S hD 2 (fun i ↦ upperAnnSeries S hD i.val) ∧
      (∀ j : Fin 3, lowerAnnIdeal hD ⊤ (2 - j.val) ≤ upperAnnSeries S hD j.val) ∧
      IsAnnihilatorNilpotent S hD ∧
      annihilatorNilpotencyIndex S hD = 2 ∧
      lowerAnnIdeal hD ⊤ 2 = ⊥ := by
  intro ℬ S hD
  have htf : (⟨true, 1⟩ : S) ≠ ⟨false, 1⟩ := fun h ↦
    Bool.noConfusion (congrArg StrongSemilattice.idx h)
  have hnoncomm : ∃ a b : S, a + b ≠ b + a := by
    let x₁ : DihedralBraceFiber 1 := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (DihedralGroup.r 1))
    let x₂ : DihedralBraceFiber 1 :=
      TrivialSkewLeftBrace.ofAdd (Additive.ofMul (DihedralGroup.sr 0))
    refine ⟨⟨true, x₁⟩, ⟨true, x₂⟩, fun h ↦ ?_⟩
    rw [StrongSemilattice.mk_add_mk, StrongSemilattice.mk_add_mk,
      StrongSemilattice.mk_inj_iff] at h
    have hmul : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 :=
      congrArg (fun p : DihedralBraceFiber 1 ↦ Additive.toMul p.toAdd) h
    revert hmul; decide
  have htop_d4 : Subgroup.upperCentralSeries (DihedralGroup (2 ^ (1 + 1))) 2 = ⊤ :=
    dihedral4_upperCentralSeries_two
  have hcent : SkewLeftBrace.IsCentrallyNilpotent (DihedralBraceFiber 1) := by
    refine ⟨2, eq_top_iff.mpr fun x _ ↦ ?_⟩
    exact (trivialSkewLeftBrace_mem_upperCentralSeries_iff 2 x).mpr (htop_d4 ▸ Subgroup.mem_top _)
  have hidx_fib : centralNilpotencyIndex (DihedralBraceFiber 1) = 2 := by
    obtain ⟨hnil, hgt_raw⟩ := dihedral_isNilpotent_and_class_gt 1
    have : Group.IsNilpotent (DihedralGroup (2 ^ (1 + 1))) := hnil
    have hle : centralNilpotencyIndex (DihedralBraceFiber 1) ≤ 2 := by
      rw [centralNilpotencyIndex_def]
      exact Nat.sInf_le (eq_top_iff.mpr fun x _ ↦
        (trivialSkewLeftBrace_mem_upperCentralSeries_iff 2 x).mpr (htop_d4 ▸ Subgroup.mem_top _))
    have hgt : 1 < centralNilpotencyIndex (DihedralBraceFiber 1) :=
      hgt_raw.trans_eq (centralNilpotencyIndex_trivial_eq_nilpotencyClass _).symm
    omega
  have hfin := annihilator_nilp_balpha_of_finite ℬ (fun _ ↦ hcent)
  have hsup : sSup (Set.range fun _ : Bool ↦ centralNilpotencyIndex (DihedralBraceFiber 1)) =
      2 := by
    have hr : (Set.range fun _ : Bool ↦ centralNilpotencyIndex (DihedralBraceFiber 1)) = {2} := by
      ext m; simp [hidx_fib]
    rw [hr, csSup_singleton]
  have hidx_eq : annihilatorNilpotencyIndex S hD = 2 := hfin.2.trans hsup
  have htop2 : upperAnnSeries S hD 2 = ⊤ :=
    (congrArg (upperAnnSeries S hD) hidx_eq).symm.trans
      (upperAnnSeries_annihilatorNilpotencyIndex hD hfin.1)
  have hser : IsAnnihilatorSeries S hD 2 (fun i ↦ upperAnnSeries S hD i.val) :=
    upperAnnSeries_isAnnihilatorSeries hD htop2
  have hlower2 : lowerAnnIdeal hD ⊤ 2 = ⊥ :=
    (congrArg (lowerAnnIdeal hD ⊤) hidx_eq).symm.trans
      (annihilatorNilpotencyIndex_eq_sInf_lowerAnnIdeal_succ hD hfin.1).2.2.1
  exact ⟨⟨⟨⟨true, 1⟩, ⟨false, 1⟩, htf⟩⟩,
    ⟨⟨true, 1⟩, ⟨false, 1⟩, htf, StrongSemilattice.mem_idempotents_iff.mpr rfl,
      StrongSemilattice.mem_idempotents_iff.mpr rfl⟩,
    hnoncomm, hser, fun j ↦ (teo_nilp hD hser j).1, hfin.1, hidx_eq, hlower2⟩

end StrongSemilatticeNilpotency

end Papers.arxiv_2307_03540
