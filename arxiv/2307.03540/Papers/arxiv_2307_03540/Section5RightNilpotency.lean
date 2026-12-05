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
public import PaperLib.GroupTheory.Semigroup.CliffordNilpotent
public import PaperLib.Algebra.SkewBrace.Series
public import PaperLib.Algebra.SkewBrace.Nilpotency
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2307_03540.Section1Basics
public import Papers.arxiv_2307_03540.Section2StructureYBE
public import Papers.arxiv_2307_03540.Section3IdealsQuotients
public import Papers.arxiv_2307_03540.Section4LeftIdeals

/-!
# Section 5: Right Nilpotency of Dual Weak Braces

Formalization of Section 5 ("Right nilpotent dual weak braces") of Catino, Mazzotta, and
Stefanelli (`arXiv:2307.03540`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with a counterexample and sharp repair for the strong semilattice
characterization of left annihilator nilpotency (`pro_right_balpha`).

## Main declarations

- `rightPowerAux`, `rightPower`, `rightPowerIdeal`, `StrongSemilattice.mem_rightPower_iff`,
  `IsRightNilpotent`, `rightNilpotencyIndex`, `isRightNilpotent_ideal`,
  `isRightNilpotent_quotient`, `isRightNilpotent_socle`: right powers $S^{(n)}$, right
  nilpotency, inheritance by ideals and quotients, and right nilpotency of the socle.
- `isRightNilpotent_of_quotient_socle`: right nilpotency of $S / \mathrm{Soc}(S)$ implies right
  nilpotency of $S$.
- `upperSocleSeries`, `mem_upperSocleSeries_succ_iff`, `IsSSeries`, `exists_isSSeries_iff`,
  `IsLeftAnnihilatorNilpotent`, `leftAnnihilatorNilpotencyIndex`: ascending socle series
  $\mathrm{Soc}_n(S)$, $s$-series, and left annihilator nilpotency.
- `isRightNilpotent_of_isLeftAnnihilatorNilpotent`: every left annihilator nilpotent dual weak
  brace is right nilpotent (`prop_right_nilp`).
- `isRightNilpotent_iff_isLeftAnnihilatorNilpotent_of_isNilpotentClifford`: equivalence of right
  nilpotency and left annihilator nilpotency when $(S, +)$ is a nilpotent Clifford semigroup.
- `mem_upperSocleSeries_strongSemilattice_iff`, `lemma_sock`, `skewSocleNilpotencyIndex`,
  `pro_right_balpha_forward`, `pro_right_balpha_infinite_counterexample`,
  `pro_right_balpha_converse_of_bddAbove`, `pro_right_balpha_of_finite`: characterization of
  $\mathrm{Soc}_k(S)$ and left annihilator nilpotency in strong semilattices of skew braces,
  infinite-index counterexample over $(\mathbb{N}, \min)$ with dihedral fibers, and sharp repair
  under bounded-index / finite-semilattice hypotheses.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open scoped commutatorElement DualFiber
open WeakLeftBrace AddInverseSemigroup InverseSemigroup

/-! ### 0. Shared Helper Lemmas for Closures, Idempotents, and Quotients -/

section ClosureHelpers

private lemma addComm_mem_addCommClosure {T : Type*} [AddInverseSemigroup T] {A B : Set T}
    {a b : T} (ha : a ∈ A) (hb : b ∈ B) :
    AddInverseSemigroup.addComm a b ∈ AddInverseSemigroup.addCommClosure A B := by
  rw [AddInverseSemigroup.addCommClosure_def, AddInverseSemigroup.addClosure_def]
  exact fun _ _ hs ↦ hs ⟨a, ha, b, hb, rfl⟩

private lemma addCommClosure_subset_iff {T : Type*} [AddInverseSemigroup T] {A B U : Set T}
    (hU : AddInverseSemigroup.IsAddInverseSubsemigroup U) :
    AddInverseSemigroup.addCommClosure A B ⊆ U ↔
      ∀ a ∈ A, ∀ b ∈ B, AddInverseSemigroup.addComm a b ∈ U := by
  refine ⟨fun h a ha b hb ↦ h (addComm_mem_addCommClosure ha hb), fun h x hx ↦ ?_⟩
  rw [AddInverseSemigroup.addCommClosure_def, AddInverseSemigroup.addClosure_def] at hx
  exact hx U hU fun _ ⟨a, ha, b, hb, hz⟩ ↦ hz ▸ h a ha b hb

private lemma addCommClosure_mono {T : Type*} [AddInverseSemigroup T] {A₁ A₂ B₁ B₂ : Set T}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    AddInverseSemigroup.addCommClosure A₁ B₁ ⊆ AddInverseSemigroup.addCommClosure A₂ B₂ :=
  (addCommClosure_subset_iff (AddInverseSemigroup.addCommClosure_def A₂ B₂ ▸
    AddInverseSemigroup.isAddInverseSubsemigroup_addClosure _)).mpr
    fun _ ha _ hb ↦ addComm_mem_addCommClosure (hA ha) (hB hb)

private lemma image_addClosure {T₁ T₂ : Type*} [AddInverseSemigroup T₁]
    [AddInverseSemigroup T₂] (f : T₁ → T₂) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hneg : ∀ a, f (-a) = -f a) (s : Set T₁) :
    f '' AddInverseSemigroup.addClosure s = AddInverseSemigroup.addClosure (f '' s) := by
  have hS := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (AddInverseSemigroup.isAddInverseSubsemigroup_addClosure s)
  have hT := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (AddInverseSemigroup.isAddInverseSubsemigroup_addClosure (f '' s))
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [AddInverseSemigroup.addClosure_def] at hx
    exact hx (f ⁻¹' AddInverseSemigroup.addClosure (f '' s))
      (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
        ⟨fun (a b : T₁) ha hb ↦ by
            change f (a + b) ∈ AddInverseSemigroup.addClosure (f '' s)
            rw [hadd a b]; exact hT.1 ha hb,
         fun (a : T₁) ha ↦ by
            change f (-a) ∈ AddInverseSemigroup.addClosure (f '' s)
            rw [hneg a]; exact hT.2 ha⟩)
      fun a ha ↦ by
        change f a ∈ AddInverseSemigroup.addClosure (f '' s)
        rw [AddInverseSemigroup.addClosure_def]; exact fun _ _ hs ↦ hs ⟨a, ha, rfl⟩
  · intro y hy; rw [AddInverseSemigroup.addClosure_def] at hy
    refine hy (f '' AddInverseSemigroup.addClosure s)
      (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
        ⟨by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨u + v, hS.1 hu hv, hadd u v⟩,
         by rintro _ ⟨u, hu, rfl⟩; exact ⟨-u, hS.2 hu, hneg u⟩⟩) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, by rw [AddInverseSemigroup.addClosure_def]; exact fun _ _ hs ↦ hs ha, rfl⟩

private lemma image_addCommClosure {T₁ T₂ : Type*} [AddInverseSemigroup T₁]
    [AddInverseSemigroup T₂] (f : AddHom T₁ T₂) (A B : Set T₁) :
    f '' AddInverseSemigroup.addCommClosure A B =
      AddInverseSemigroup.addCommClosure (f '' A) (f '' B) := by
  rw [AddInverseSemigroup.addCommClosure_def, AddInverseSemigroup.addCommClosure_def,
    image_addClosure f (map_add f) (AddInverseSemigroup.map_neg f)]
  congr 1; ext y
  exact ⟨(by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
             exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_addComm f a b).symm⟩),
         (by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
             exact ⟨_, ⟨a, ha, b, hb, rfl⟩, map_addComm f a b⟩)⟩

private lemma image_addLowerCentralSeries {T₁ T₂ : Type*} [AddInverseSemigroup T₁]
    [AddInverseSemigroup T₂] (f : AddHom T₁ T₂) (hf : Function.Surjective f) (n : ℕ) :
    f '' AddInverseSemigroup.lowerCentralSeries T₁ n =
      AddInverseSemigroup.lowerCentralSeries T₂ n := by
  induction n with
  | zero => simp [AddInverseSemigroup.lowerCentralSeries_zero, Set.image_univ_of_surjective hf]
  | succ n ih =>
    rw [AddInverseSemigroup.lowerCentralSeries_succ, AddInverseSemigroup.lowerCentralSeries_succ,
      image_addCommClosure, ih, Set.image_univ_of_surjective hf]

private lemma image_dotClosure {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (X Y : Set S) :
    f '' dotClosure X Y = dotClosure (f '' X) (f '' Y) := by
  rw [dotClosure_def, dotClosure_def, image_addClosure f (map_add f) f.map_neg]
  congr 1; ext y
  exact ⟨(by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
             exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (WeakLeftBraceHom.map_braceDot f a b).symm⟩),
         (by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
             exact ⟨_, ⟨a, ha, b, hb, rfl⟩, WeakLeftBraceHom.map_braceDot f a b⟩)⟩

private lemma add_idem_mem_mul_idem {S : Type*} [WeakLeftBrace S] (a : S) :
    AddInverseSemigroup.idem a ∈ InverseSemigroup.idempotents S :=
  mem_add_idempotents_iff_mem_mul_idempotents.mp (AddInverseSemigroup.idem_mem_idempotents a)

private lemma isAddInverseSubsemigroup_idempotents (S : Type*) [WeakLeftBrace S] :
    AddInverseSemigroup.IsAddInverseSubsemigroup (InverseSemigroup.idempotents S) :=
  have h := isWeakSubbrace_iff.mp (isWeakSubbrace_idempotents S)
  AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr ⟨h.2.1, h.2.2.1⟩

private lemma isAddInverseSubsemigroup_ideal {S : Type*} [WeakLeftBrace S]
    (I : WeakLeftBrace.Ideal S) :
    AddInverseSemigroup.IsAddInverseSubsemigroup (I : Set S) :=
  AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
    ⟨fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha⟩

private lemma dotClosure_idempotents_univ (S : Type*) [WeakLeftBrace S] :
    dotClosure (InverseSemigroup.idempotents S) Set.univ = InverseSemigroup.idempotents S := by
  refine Set.Subset.antisymm ?_ (idempotents_subset_dotClosure Set.Subset.rfl (Set.subset_univ _))
  refine (dotClosure_subset_iff (isAddInverseSubsemigroup_idempotents S)).mpr fun e he a _ ↦ ?_
  rw [braceDot_eq_lambdaFun_sub, WeakLeftBrace.lambdaFun_idem_eq_add he,
    AddInverseSemigroup.sub_eq_add_neg, add_assoc, ← AddInverseSemigroup.idem_eq_add_neg,
    ← mem_add_idempotents_iff_mem_mul_idempotents]
  exact AddInverseSemigroup.add_mem_idempotents
    (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)
    (AddInverseSemigroup.idem_mem_idempotents a)

private lemma ideal_eq_of_mk_bot_eq {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {x y : S} (h : WeakLeftBrace.Ideal.Quotient.mk hD (⊥ : WeakLeftBrace.Ideal S) x =
      WeakLeftBrace.Ideal.Quotient.mk hD (⊥ : WeakLeftBrace.Ideal S) y) : x = y := by
  obtain ⟨hid, hmem⟩ := (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD _).mp h
  have ha := mem_add_idempotents_iff_mem_mul_idempotents.mpr (WeakLeftBrace.Ideal.mem_bot.mp hmem)
  have hself : AddInverseSemigroup.idem (-x + y) = -x + y := by
    rw [AddInverseSemigroup.idem_eq_add_neg,
      AddInverseSemigroup.neg_eq_self_of_mem_idempotents ha,
      AddInverseSemigroup.mem_idempotents_iff.mp ha]
  have hidem_eq : -x + y = AddInverseSemigroup.idem x := by
    rw [← hself, WeakLeftBrace.idem_add, WeakLeftBrace.idem_neg, ← hid,
      AddInverseSemigroup.mem_idempotents_iff.mp (AddInverseSemigroup.idem_mem_idempotents x)]
  calc x = x + AddInverseSemigroup.idem x := (WeakLeftBrace.add_idem_self x).symm
    _ = x + (-x + y) := by rw [hidem_eq]
    _ = AddInverseSemigroup.idem x + y := by
      rw [← add_assoc, ← AddInverseSemigroup.idem_eq_add_neg]
    _ = y := by rw [hid, AddInverseSemigroup.idem_add_self]

private lemma mk_surj_idempotents {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) :
    WeakLeftBrace.Ideal.Quotient.mk hD I '' InverseSemigroup.idempotents S =
      InverseSemigroup.idempotents (WeakLeftBrace.Ideal.Quotient hD I) := by
  ext q; refine ⟨fun ⟨e, he, hqe⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rw [← hqe, InverseSemigroup.mem_idempotents_iff,
      ← (WeakLeftBrace.Ideal.Quotient.mk hD I).map_mul,
      InverseSemigroup.mem_idempotents_iff.mp he]
  · obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I q
    have hker : a ∈ I := by
      rw [← WeakLeftBrace.Ideal.Quotient.ker_mk (hD := hD) (I := I), WeakLeftBraceHom.mem_ker]
      exact hq
    refine ⟨AddInverseSemigroup.idem a, add_idem_mem_mul_idem a,
      (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD I).mpr ⟨AddInverseSemigroup.idem_idem a, ?_⟩⟩
    rwa [AddInverseSemigroup.neg_idem, AddInverseSemigroup.idem_add_self]

end ClosureHelpers

/-! ### 1. Right Power $S^{(n)}$ and Right Nilpotency (`arXiv.tex:943-967`) -/

section RightPowersAndNilpotency

/-- Auxiliary $0$-indexed right power sequence $S^{(k+1)}$ on a weak left brace $S$:
`0 ↦ Set.univ` and `k + 1 ↦ dotClosure (rightPowerAux S k) Set.univ`. -/
def rightPowerAux (S : Type*) [WeakLeftBrace S] : ℕ → Set S
  | 0 => Set.univ
  | k + 1 => dotClosure (rightPowerAux S k) Set.univ

@[simp, grind =] theorem rightPowerAux_zero (S : Type*) [WeakLeftBrace S] :
    rightPowerAux S 0 = Set.univ := by rfl

@[simp, grind =] theorem rightPowerAux_succ (S : Type*) [WeakLeftBrace S] (k : ℕ) :
    rightPowerAux S (k + 1) = dotClosure (rightPowerAux S k) Set.univ := by rfl

/-- The $n$-th right power $S^{(n)}$ (`rightPower S n`) of a weak left brace $S$, defined so that
$S^{(1)} = S$ (`Set.univ`) and $S^{(n+1)} = S^{(n)} \cdot S$ for all $n \ge 1$. -/
def rightPower (S : Type*) [WeakLeftBrace S] (n : ℕ) : Set S :=
  rightPowerAux S (n - 1)

/-- Unapplied definitional equality for `rightPower`. -/
theorem rightPower_def (S : Type*) [WeakLeftBrace S] :
    rightPower S = fun n ↦ rightPowerAux S (n - 1) := by rfl

/-- Evaluation of `rightPower` at `n`. -/
theorem rightPower_apply (S : Type*) [WeakLeftBrace S] (n : ℕ) :
    rightPower S n = rightPowerAux S (n - 1) := by rfl

@[simp, grind =] theorem rightPower_one (S : Type*) [WeakLeftBrace S] :
    rightPower S 1 = Set.univ := by rfl

@[simp, grind =] theorem rightPower_zero (S : Type*) [WeakLeftBrace S] :
    rightPower S 0 = Set.univ := by rfl

theorem rightPower_add_one (S : Type*) [WeakLeftBrace S] (n : ℕ) :
    rightPower S (n + 1) = rightPowerAux S n := by rfl

/-- Inductive step $S^{(n+1)} = S^{(n)} \cdot S$ for $n \ge 1$. -/
theorem rightPower_succ {S : Type*} [WeakLeftBrace S] {n : ℕ} (hn : 1 ≤ n) :
    rightPower S (n + 1) = dotClosure (rightPower S n) Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rightPower_add_one, rightPowerAux_succ, rightPower_add_one]

/-- Every term `rightPowerAux S k` contains all idempotents $E(S)$. -/
theorem idempotents_subset_rightPowerAux (S : Type*) [WeakLeftBrace S] (k : ℕ) :
    InverseSemigroup.idempotents S ⊆ rightPowerAux S k := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih => exact idempotents_subset_dotClosure ih (Set.subset_univ _)

/-- Every term `rightPower S n` contains all idempotents $E(S)$. -/
theorem idempotents_subset_rightPower (S : Type*) [WeakLeftBrace S] (n : ℕ) :
    InverseSemigroup.idempotents S ⊆ rightPower S n :=
  idempotents_subset_rightPowerAux S (n - 1)

/-- Every `WeakLeftBraceHom` maps `rightPowerAux S k` into `rightPowerAux T k`. -/
theorem image_rightPowerAux_subset {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (k : ℕ) :
    f '' rightPowerAux S k ⊆ rightPowerAux T k := by
  induction k with
  | zero => rw [rightPowerAux_zero, rightPowerAux_zero]; exact Set.subset_univ _
  | succ k ih =>
    rw [rightPowerAux_succ, rightPowerAux_succ, image_dotClosure]
    exact dotClosure_mono ih (Set.subset_univ _)

/-- Surjective weak left brace homomorphisms preserve `rightPowerAux`. -/
theorem image_rightPowerAux {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    {f : WeakLeftBraceHom S T} (hf : Function.Surjective f) (k : ℕ) :
    f '' rightPowerAux S k = rightPowerAux T k := by
  induction k with
  | zero => rw [rightPowerAux_zero, rightPowerAux_zero, Set.image_univ_of_surjective hf]
  | succ k ih =>
    rw [rightPowerAux_succ, rightPowerAux_succ, image_dotClosure, ih,
      Set.image_univ_of_surjective hf]

/-- Surjective weak left brace homomorphisms preserve `rightPower`. -/
theorem image_rightPower {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    {f : WeakLeftBraceHom S T} (hf : Function.Surjective f) (n : ℕ) :
    f '' rightPower S n = rightPower T n :=
  image_rightPowerAux hf (n - 1)

/-- Equivalence transport for `rightPowerAux`. -/
theorem mem_rightPowerAux_equiv_iff {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (k : ℕ) (x : S) :
    e x ∈ rightPowerAux T k ↔ x ∈ rightPowerAux S k := by
  have hsurj : Function.Surjective e.toWeakLeftBraceHom := fun y ↦
    ⟨e.symm y, by rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, e.apply_symm_apply]⟩
  rw [← image_rightPowerAux (f := e.toWeakLeftBraceHom) hsurj k]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
    fun hx ↦ ⟨x, hx, WeakLeftBraceEquiv.toWeakLeftBraceHom_apply e x⟩⟩
  rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply] at hyx; exact (e.injective hyx) ▸ hy

private lemma map_skew_rightPower_mem {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (k : ℕ) {a : A} (ha : a ∈ SkewLeftBrace.rightPower A k) :
    f a ∈ SkewLeftBrace.rightPower B k := by
  rw [SkewLeftBrace.mem_rightPower_iff] at ha ⊢
  exact ((SkewLeftBrace.rightSeries_mono_left (Set.subset_univ _) _ k).trans
    (SkewLeftBrace.rightSeries_mono_right _ (Set.subset_univ _) k))
    (SkewLeftBrace.map_rightSeries f Set.univ Set.univ k ▸
      AddSubgroup.mem_map_of_mem f.toAddMonoidHom ha)

private lemma mem_rightPowerAux_strongSemilattice_iff {Y : Type*} [SemilatticeInf Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (k : ℕ) (x : WeakLeftBrace.StrongSemilattice ℬ) :
    x ∈ rightPowerAux (WeakLeftBrace.StrongSemilattice ℬ) k ↔
      x.val ∈ SkewLeftBrace.rightPower (B x.idx) k := by
  let S := WeakLeftBrace.StrongSemilattice ℬ
  induction k generalizing x with
  | zero =>
    rw [rightPowerAux_zero, SkewLeftBrace.rightPower_zero]
    exact ⟨fun _ ↦ SkewLeftBrace.Ideal.mem_top _, fun _ ↦ Set.mem_univ _⟩
  | succ k ih =>
    have hinv : WeakLeftBrace.StrongSemilattice.IsInvariantIdealFamily ℬ
        (fun α ↦ SkewLeftBrace.rightPower (B α) (k + 1)) :=
      (isInvariantIdealFamily_iff ℬ _).mpr fun α β h a ha ↦
        map_skew_rightPower_mem (ℬ.map h) (k + 1) ha
    let I_succ : WeakLeftBrace.Ideal S := idealOfInvariantFamily ℬ _ hinv
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [← mem_idealOfInvariantFamily_iff ℬ _ hinv x]
      refine ((dotClosure_subset_iff (isAddInverseSubsemigroup_ideal I_succ)).mpr
        fun u hu v _ ↦ ?_) hx
      rw [SetLike.mem_coe, mem_idealOfInvariantFamily_iff, StrongSemilattice.braceDot_apply]
      have hu' := map_skew_rightPower_mem (ℬ.map (inf_le_left : u.idx ⊓ v.idx ≤ u.idx)) k
        ((ih u).mp hu)
      change SkewLeftBrace.star (ℬ.map inf_le_left u.val) (ℬ.map inf_le_right v.val) ∈
        SkewLeftBrace.rightPower (B (u.idx ⊓ v.idx)) (k + 1)
      rw [← SkewLeftBrace.Ideal.mem_toAddSubgroup, SkewLeftBrace.toAddSubgroup_rightPower_succ]
      exact SkewLeftBrace.star_mem_starSubgroup hu' (Set.mem_univ _)
    · rcases x with ⟨α, a⟩; intro ha; dsimp only at ha
      rw [← SkewLeftBrace.Ideal.mem_toAddSubgroup,
        SkewLeftBrace.toAddSubgroup_rightPower_succ] at ha
      have hdot := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
        (isAddInverseSubsemigroup_dotClosure (rightPowerAux S k) Set.univ)
      let K : AddSubgroup (B α) :=
        { carrier := {u : B α | (⟨α, u⟩ : S) ∈ rightPowerAux S (k + 1)}
          zero_mem' := by
            change (⟨α, 0⟩ : S) ∈ rightPowerAux S (k + 1); rw [← SkewLeftBrace.one_eq_zero]
            exact idempotents_subset_rightPowerAux S (k + 1)
              (WeakLeftBrace.StrongSemilattice.mem_idempotents_iff.mpr rfl)
          add_mem' := fun {u v} hu hv ↦ by
            change (⟨α, u + v⟩ : S) ∈ rightPowerAux S (k + 1)
            rw [← WeakLeftBrace.StrongSemilattice.mk_add_mk]; exact hdot.1 hu hv
          neg_mem' := fun {u} hu ↦ by
            change (⟨α, -u⟩ : S) ∈ rightPowerAux S (k + 1)
            rw [← WeakLeftBrace.StrongSemilattice.neg_mk]; exact hdot.2 hu }
      have hle : SkewLeftBrace.starSubgroup (SkewLeftBrace.rightPower (B α) k : Set (B α))
          Set.univ ≤ K := SkewLeftBrace.starSubgroup_le_iff.mpr fun u hu b _ ↦ by
        change (⟨α, SkewLeftBrace.star u b⟩ : S) ∈ rightPowerAux S (k + 1)
        rw [← StrongSemilattice.braceDot_eq_mk_star ℬ u b, rightPowerAux_succ]
        exact braceDot_mem_dotClosure ((ih ⟨α, u⟩).mpr hu) (Set.mem_univ _)
      exact hle ha

/-- Fiberwise characterization of `rightPower (StrongSemilattice ℬ) n` (`arXiv.tex:952`):
$\langle \alpha, a \rangle \in S^{(n)} \iff a \in B_\alpha^{(n)}$. -/
theorem StrongSemilattice.mem_rightPower_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) (n : ℕ)
    (x : WeakLeftBrace.StrongSemilattice ℬ) :
    x ∈ rightPower (WeakLeftBrace.StrongSemilattice ℬ) n ↔
      x.val ∈ SkewLeftBrace.rightPower (B x.idx) (n - 1) :=
  mem_rightPowerAux_strongSemilattice_iff ℬ (n - 1) x

private lemma rightPowerAux_isIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (k : ℕ) :
    ∃ I : WeakLeftBrace.Ideal S, (I : Set S) = rightPowerAux S k := by
  let _ : Fact (IsDual S) := ⟨hD⟩
  let ℬ := dualBundle S hD
  let e := equivStrongSemilattice S hD
  have hinv : WeakLeftBrace.StrongSemilattice.IsInvariantIdealFamily ℬ
      (fun α ↦ SkewLeftBrace.rightPower (DualFiber S α) k) :=
    (isInvariantIdealFamily_iff ℬ _).mpr fun α β h a ha ↦ map_skew_rightPower_mem (ℬ.map h) k ha
  refine ⟨(idealOrderIsoOfEquiv e).symm (idealOfInvariantFamily ℬ _ hinv), Set.ext fun a ↦ ?_⟩
  rw [SetLike.mem_coe, mem_idealOrderIsoOfEquiv_symm_iff, mem_idealOfInvariantFamily_iff,
    ← mem_rightPowerAux_strongSemilattice_iff ℬ k (e a), mem_rightPowerAux_equiv_iff e k a]

/-- Proposition (`arXiv.tex:949-953`): in any dual weak brace $S$, $S^{(n)}$ is a two-sided ideal
of $S$ for every $n \in \mathbb{N}$ (for $n \ge 1$ matching the paper, and $S^{(0)} = \top$). -/
noncomputable def rightPowerIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (n : ℕ) :
    WeakLeftBrace.Ideal S :=
  let I := Classical.choose (rightPowerAux_isIdeal hD (n - 1))
  have hI : (I : Set S) = rightPower S n :=
    (Classical.choose_spec (rightPowerAux_isIdeal hD (n - 1))).trans (rightPower_apply S n).symm
  { carrier := rightPower S n, idempotents_subset' := hI ▸ I.idempotents_subset',
    add_mem' := hI ▸ I.add_mem', neg_mem' := hI ▸ I.neg_mem',
    lambda_mem' := hI ▸ I.lambda_mem', add_normal' := hI ▸ I.add_normal',
    mul_normal' := hI ▸ I.mul_normal' }

@[simp, grind =] theorem coe_rightPowerIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (n : ℕ) : (rightPowerIdeal hD n : Set S) = rightPower S n := by rfl

@[simp, grind =] theorem mem_rightPowerIdeal_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (n : ℕ) {x : S} : x ∈ rightPowerIdeal hD n ↔ x ∈ rightPower S n := by rfl

/-- Antitonicity of `rightPower` in any dual weak brace $S$: $m \le n \implies S^{(n)} \subseteq
S^{(m)}$. -/
theorem rightPower_antitone {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    Antitone (rightPower S) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rightPower_zero, rightPower_one]
  · rw [rightPower_succ hn]; exact (lemma_ideali_2 hD (rightPowerIdeal hD n)).2

/-- A weak left brace $S$ is **right nilpotent** (`IsRightNilpotent S`) if $S^{(n)} = E(S)$ for
some $n \ge 1$ (`arXiv.tex:959-960`). -/
def IsRightNilpotent (S : Type*) [WeakLeftBrace S] : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ rightPower S n = InverseSemigroup.idempotents S

/-- Definitional unfolding of `IsRightNilpotent`. -/
theorem isRightNilpotent_def (S : Type*) [WeakLeftBrace S] :
    IsRightNilpotent S = (∃ n : ℕ, 1 ≤ n ∧ rightPower S n = InverseSemigroup.idempotents S) := by
  rfl

/-- Characterization of `IsRightNilpotent`. -/
@[simp, grind =] theorem isRightNilpotent_iff (S : Type*) [WeakLeftBrace S] :
    IsRightNilpotent S ↔ ∃ n : ℕ, 1 ≤ n ∧ rightPower S n = InverseSemigroup.idempotents S :=
  Iff.rfl

/-- The **right nilpotency index** of $S$ (`arXiv.tex:961`): the smallest positive integer $m$
such that $S^{(m+1)} = E(S)$. -/
noncomputable def rightNilpotencyIndex (S : Type*) [WeakLeftBrace S] : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ rightPower S (m + 1) = InverseSemigroup.idempotents S}

/-- Definitional unfolding of `rightNilpotencyIndex`. -/
theorem rightNilpotencyIndex_def (S : Type*) [WeakLeftBrace S] :
    rightNilpotencyIndex S =
      sInf {m : ℕ | 1 ≤ m ∧ rightPower S (m + 1) = InverseSemigroup.idempotents S} := by rfl

/-- If $S^{(n)} = E(S)$, then $S^{(n+1)} = E(S)$ as well. -/
theorem rightPower_succ_eq_idempotents_of_eq {S : Type*} [WeakLeftBrace S] {n : ℕ}
    (hn : 1 ≤ n) (h : rightPower S n = InverseSemigroup.idempotents S) :
    rightPower S (n + 1) = InverseSemigroup.idempotents S := by
  rw [rightPower_succ hn, h, dotClosure_idempotents_univ]

/-- Characterization of `IsRightNilpotent S` using `m + 1` with `1 ≤ m`. -/
theorem isRightNilpotent_iff_exists_succ (S : Type*) [WeakLeftBrace S] :
    IsRightNilpotent S ↔
      ∃ m : ℕ, 1 ≤ m ∧ rightPower S (m + 1) = InverseSemigroup.idempotents S := by
  refine ⟨fun ⟨n, hn, heq⟩ ↦ ?_, fun ⟨m, hm, heq⟩ ↦ ⟨m + 1, by omega, heq⟩⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · exact ⟨1, le_rfl, rightPower_succ_eq_idempotents_of_eq le_rfl heq⟩
  · exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- When `IsRightNilpotent S` holds, `rightNilpotencyIndex S` satisfies `1 ≤ index` and
`rightPower S (index + 1) = E(S)`. -/
theorem rightPower_rightNilpotencyIndex {S : Type*} [WeakLeftBrace S] (h : IsRightNilpotent S) :
    1 ≤ rightNilpotencyIndex S ∧
      rightPower S (rightNilpotencyIndex S + 1) = InverseSemigroup.idempotents S := by
  obtain ⟨m, hm⟩ := (isRightNilpotent_iff_exists_succ S).mp h
  exact Nat.sInf_mem
    (s := {m : ℕ | 1 ≤ m ∧ rightPower S (m + 1) = InverseSemigroup.idempotents S}) ⟨m, hm⟩

/-- Equivalence invariance of `IsRightNilpotent`. -/
theorem isRightNilpotent_congr {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) : IsRightNilpotent S ↔ IsRightNilpotent T := by
  have hinj : Function.Injective e.toWeakLeftBraceHom := fun x y hxy ↦ by
    rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply,
      WeakLeftBraceEquiv.toWeakLeftBraceHom_apply] at hxy
    exact e.injective hxy
  have himg : e.toWeakLeftBraceHom '' InverseSemigroup.idempotents S =
      InverseSemigroup.idempotents T := Set.ext fun y ↦ ⟨by
      rintro ⟨x, hx, rfl⟩
      rw [InverseSemigroup.mem_idempotents_iff, WeakLeftBraceEquiv.toWeakLeftBraceHom_apply,
        ← e.map_mul, InverseSemigroup.mem_idempotents_iff.mp hx],
    fun hy ↦ ⟨e.symm y, by
        rw [InverseSemigroup.mem_idempotents_iff, ← e.symm.map_mul,
          InverseSemigroup.mem_idempotents_iff.mp hy],
      by rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, e.apply_symm_apply]⟩⟩
  have hsurj : Function.Surjective e.toWeakLeftBraceHom := fun y ↦
    ⟨e.symm y, by rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, e.apply_symm_apply]⟩
  refine exists_congr fun n ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← image_rightPower (f := e.toWeakLeftBraceHom) hsurj n, h, himg],
     fun h ↦ Set.image_injective.mpr hinj <|
       (image_rightPower (f := e.toWeakLeftBraceHom) hsurj n).trans (h.trans himg.symm)⟩

private lemma rightPower_ideal_eq_idempotents {S : Type*} [WeakLeftBrace S]
    (I : WeakLeftBrace.Ideal S) {m : ℕ}
    (heq : rightPower S (m + 1) = InverseSemigroup.idempotents S) :
    rightPower I (m + 1) = InverseSemigroup.idempotents I := by
  refine Set.Subset.antisymm ?_ (idempotents_subset_rightPower I (m + 1))
  intro x hx
  have hxS : I.subtype x ∈ rightPower S (m + 1) :=
    image_rightPowerAux_subset I.subtype m ⟨x, hx, rfl⟩
  rw [heq, InverseSemigroup.mem_idempotents_iff, ← I.subtype.map_mul,
    WeakLeftBrace.Ideal.subtype_apply, WeakLeftBrace.Ideal.subtype_apply] at hxS
  exact InverseSemigroup.mem_idempotents_iff.mpr (Subtype.ext hxS)

/-- Every ideal $I$ of a right nilpotent weak brace $S$ is right nilpotent (`arXiv.tex:967`). -/
theorem isRightNilpotent_ideal {S : Type*} [WeakLeftBrace S] (I : WeakLeftBrace.Ideal S)
    (h : IsRightNilpotent S) : IsRightNilpotent I := by
  obtain ⟨m, hm, heq⟩ := (isRightNilpotent_iff_exists_succ S).mp h
  exact (isRightNilpotent_iff_exists_succ I).mpr ⟨m, hm, rightPower_ideal_eq_idempotents I heq⟩

/-- If `IsRightNilpotent S`, then `rightNilpotencyIndex I ≤ rightNilpotencyIndex S` for any
ideal `I`. -/
theorem rightNilpotencyIndex_ideal_le {S : Type*} [WeakLeftBrace S] (I : WeakLeftBrace.Ideal S)
    (h : IsRightNilpotent S) : rightNilpotencyIndex I ≤ rightNilpotencyIndex S := by
  obtain ⟨hm, heq⟩ := rightPower_rightNilpotencyIndex h
  exact Nat.sInf_le ⟨hm, rightPower_ideal_eq_idempotents I heq⟩

private lemma rightPower_quotient_eq_idempotents {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) {m : ℕ}
    (heq : rightPower S (m + 1) = InverseSemigroup.idempotents S) :
    rightPower (WeakLeftBrace.Ideal.Quotient hD I) (m + 1) =
      InverseSemigroup.idempotents (WeakLeftBrace.Ideal.Quotient hD I) := by
  rw [← image_rightPower (WeakLeftBrace.Ideal.Quotient.mk_surjective hD I) (m + 1), heq,
    mk_surj_idempotents hD I]

/-- Every quotient $S / I$ of a right nilpotent dual weak brace $S$ is right nilpotent
(`arXiv.tex:967`). -/
theorem isRightNilpotent_quotient {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (h : IsRightNilpotent S) :
    IsRightNilpotent (WeakLeftBrace.Ideal.Quotient hD I) := by
  obtain ⟨m, hm, heq⟩ := (isRightNilpotent_iff_exists_succ S).mp h
  exact (isRightNilpotent_iff_exists_succ _).mpr
    ⟨m, hm, rightPower_quotient_eq_idempotents hD I heq⟩

/-- If `IsRightNilpotent S`, then
`rightNilpotencyIndex (Quotient hD I) ≤ rightNilpotencyIndex S`. -/
theorem rightNilpotencyIndex_quotient_le {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (h : IsRightNilpotent S) :
    rightNilpotencyIndex (WeakLeftBrace.Ideal.Quotient hD I) ≤ rightNilpotencyIndex S := by
  obtain ⟨hm, heq⟩ := rightPower_rightNilpotencyIndex h
  exact Nat.sInf_le ⟨hm, rightPower_quotient_eq_idempotents hD I heq⟩

/-- Rewrite of $\mathrm{Soc}(S)$ via `braceDot` (`arXiv.tex:968-971`):
$a \in \mathrm{Soc}(S) \iff \forall b \in S,\; a \cdot b \in E(S) \land a + b = b + a$. -/
theorem mem_socle_iff_braceDot {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {a : S} :
    a ∈ socle S hD ↔ ∀ b : S, braceDot a b ∈ InverseSemigroup.idempotents S ∧ a + b = b + a := by
  rw [WeakLeftBrace.mem_socle_iff]
  exact forall_congr' fun b ↦
    and_congr_left fun _ ↦ (braceDot_mem_idempotents_iff_add_eq_mul hD a b).symm

private lemma rightPower_two_socle {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    rightPower (socle S hD) 2 = InverseSemigroup.idempotents (socle S hD) := by
  refine Set.Subset.antisymm ?_ (idempotents_subset_rightPower (socle S hD) 2)
  rw [rightPower_add_one, rightPowerAux_succ, rightPowerAux_zero]
  refine (dotClosure_subset_iff (isAddInverseSubsemigroup_idempotents (socle S hD))).mpr
    fun x _ y _ ↦ ?_
  have hdot := ((mem_socle_iff_braceDot hD).mp x.2 y.1).1
  rw [← WeakLeftBrace.Ideal.subtype_apply (socle S hD) x,
    ← WeakLeftBrace.Ideal.subtype_apply (socle S hD) y,
    ← WeakLeftBraceHom.map_braceDot (socle S hD).subtype x y,
    InverseSemigroup.mem_idempotents_iff, ← (socle S hD).subtype.map_mul,
    WeakLeftBrace.Ideal.subtype_apply, WeakLeftBrace.Ideal.subtype_apply] at hdot
  exact InverseSemigroup.mem_idempotents_iff.mpr (Subtype.ext hdot)

/-- The socle $\mathrm{Soc}(S)$ of any dual weak brace is right nilpotent of index $1$
(`arXiv.tex:968`). -/
theorem isRightNilpotent_socle {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    IsRightNilpotent (socle S hD) :=
  (isRightNilpotent_iff_exists_succ (socle S hD)).mpr ⟨1, le_rfl, rightPower_two_socle hD⟩

/-- The right nilpotency index of `WeakLeftBrace.socle S hD` equals `1`. -/
theorem rightNilpotencyIndex_socle {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    rightNilpotencyIndex (socle S hD) = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, rightPower_two_socle hD⟩)
    (rightPower_rightNilpotencyIndex (isRightNilpotent_socle hD)).1

end RightPowersAndNilpotency

/-! ### 2. Right Nilpotency via the Socle Quotient (`arXiv.tex:974-980`) -/

section SocleQuotient

private lemma rightPower_succ_eq_idempotents_of_quotient_socle {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) {m : ℕ} (hm : 1 ≤ m)
    (heq : rightPower (WeakLeftBrace.Ideal.Quotient hD (socle S hD)) m =
      InverseSemigroup.idempotents (WeakLeftBrace.Ideal.Quotient hD (socle S hD))) :
    rightPower S (m + 1) = InverseSemigroup.idempotents S := by
  have hsub_soc : rightPower S m ⊆ (socle S hD : Set S) := fun a ha ↦ by
    have hqa : WeakLeftBrace.Ideal.Quotient.mk hD (socle S hD) a ∈
        InverseSemigroup.idempotents (WeakLeftBrace.Ideal.Quotient hD (socle S hD)) :=
      heq ▸ image_rightPower (WeakLeftBrace.Ideal.Quotient.mk_surjective hD (socle S hD)) m ▸
        ⟨a, ha, rfl⟩
    change a ∈ socle S hD
    rw [← WeakLeftBrace.Ideal.Quotient.ker_mk (hD := hD) (I := socle S hD),
      WeakLeftBraceHom.mem_ker]
    exact hqa
  refine Set.Subset.antisymm ?_ (idempotents_subset_rightPower S (m + 1))
  rw [rightPower_succ hm]
  exact (dotClosure_mono hsub_soc Set.Subset.rfl).trans
    ((dotClosure_subset_iff (isAddInverseSubsemigroup_idempotents S)).mpr fun a ha b _ ↦
      ((mem_socle_iff_braceDot hD).mp ha b).1)

/-- Proposition (`arXiv.tex:974-980`): if $S / \mathrm{Soc}(S)$ is right nilpotent, then $S$ is
right nilpotent. -/
theorem isRightNilpotent_of_quotient_socle {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (hQ : IsRightNilpotent (WeakLeftBrace.Ideal.Quotient hD (socle S hD))) :
    IsRightNilpotent S := by
  obtain ⟨m, hm, heq⟩ := (isRightNilpotent_iff _).mp hQ
  exact (isRightNilpotent_iff S).mpr
    ⟨m + 1, by omega, rightPower_succ_eq_idempotents_of_quotient_socle hD hm heq⟩

/-- Index bound for `isRightNilpotent_of_quotient_socle`:
`rightNilpotencyIndex S ≤ rightNilpotencyIndex (Quotient hD (socle S hD)) + 1`. -/
theorem rightNilpotencyIndex_le_quotient_socle_add_one {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (hQ : IsRightNilpotent (WeakLeftBrace.Ideal.Quotient hD (socle S hD))) :
    rightNilpotencyIndex S ≤
      rightNilpotencyIndex (WeakLeftBrace.Ideal.Quotient hD (socle S hD)) + 1 := by
  obtain ⟨hm, heq⟩ := rightPower_rightNilpotencyIndex hQ
  exact Nat.sInf_le ⟨by omega,
    rightPower_succ_eq_idempotents_of_quotient_socle hD (by omega) heq⟩

end SocleQuotient

/-! ### 3. Ascending Socle Series $\mathrm{Soc}_n(S)$ and $s$-Series (`arXiv.tex:988-1012`) -/

section UpperSocleAndSSeries

/-- The **ascending socle series** $\mathrm{Soc}_n(S)$ (`arXiv.tex:988-992`) of a dual weak
brace $S$: $\mathrm{Soc}_0(S) = E(S)$ (`⊥`) and
$\mathrm{Soc}_{n+1}(S) / \mathrm{Soc}_n(S) = \mathrm{Soc}(S / \mathrm{Soc}_n(S))$. -/
def upperSocleSeries (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    ℕ → WeakLeftBrace.Ideal S
  | 0 => ⊥
  | n + 1 =>
    idealComap (WeakLeftBrace.Ideal.Quotient.mk hD (upperSocleSeries S hD n))
      (socle (WeakLeftBrace.Ideal.Quotient hD (upperSocleSeries S hD n))
        (WeakLeftBrace.Ideal.Quotient.isDual hD (upperSocleSeries S hD n)))

@[simp, grind =] theorem upperSocleSeries_zero (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    upperSocleSeries S hD 0 = ⊥ := by rfl

theorem upperSocleSeries_succ (S : Type*) [WeakLeftBrace S] (hD : IsDual S) (n : ℕ) :
    upperSocleSeries S hD (n + 1) =
      idealComap (WeakLeftBrace.Ideal.Quotient.mk hD (upperSocleSeries S hD n))
        (socle (WeakLeftBrace.Ideal.Quotient hD (upperSocleSeries S hD n))
          (WeakLeftBrace.Ideal.Quotient.isDual hD (upperSocleSeries S hD n))) := by rfl

private lemma neg_add_swap_eq_neg_addComm {T : Type*} [AddInverseSemigroup T] (a b : T) :
    -(a + b) + (b + a) = -AddInverseSemigroup.addComm a b := by
  simp only [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
    AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg, add_assoc]

private lemma mk_mem_socle_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) {a : S} :
    WeakLeftBrace.Ideal.Quotient.mk hD I a ∈
        socle (WeakLeftBrace.Ideal.Quotient hD I) (WeakLeftBrace.Ideal.Quotient.isDual hD I) ↔
      ∀ b : S, braceDot a b ∈ I ∧ AddInverseSemigroup.addComm a b ∈ I := by
  let q := WeakLeftBrace.Ideal.Quotient.mk hD I
  rw [mem_socle_iff_braceDot (WeakLeftBrace.Ideal.Quotient.isDual hD I)]
  refine ⟨fun h b ↦ ?_, fun h y ↦ ?_⟩
  · have hb := h (q b)
    refine ⟨?_, ?_⟩
    · have hdot := hb.1; rw [← WeakLeftBraceHom.map_braceDot] at hdot
      rwa [← WeakLeftBrace.Ideal.Quotient.ker_mk (hD := hD) (I := I), WeakLeftBraceHom.mem_ker]
    · have hcomm : q (a + b) = q (b + a) := by rw [q.map_add, q.map_add]; exact hb.2
      have hmem := ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD I).mp hcomm).2
      rw [neg_add_swap_eq_neg_addComm] at hmem
      have hmem' := I.neg_mem hmem; rwa [AddInverseSemigroup.neg_neg] at hmem'
  · obtain ⟨b, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I y
    refine ⟨?_, ?_⟩
    · rw [← WeakLeftBraceHom.map_braceDot, ← WeakLeftBraceHom.mem_ker q,
        WeakLeftBrace.Ideal.Quotient.ker_mk]; exact (h b).1
    · rw [← q.map_add, ← q.map_add, WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD I]
      refine ⟨?_, by rw [neg_add_swap_eq_neg_addComm]; exact I.neg_mem (h b).2⟩
      rw [WeakLeftBrace.idem_add, WeakLeftBrace.idem_add]
      exact AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.idem_mem_idempotents a) (AddInverseSemigroup.idem_mem_idempotents b)

/-- Elementwise characterization of `upperSocleSeries` (`arXiv.tex:994`):
$a \in \mathrm{Soc}_{n+1}(S) \iff \forall b \in S,\; a \cdot b \in \mathrm{Soc}_n(S) \land
[a, b]_+ \in \mathrm{Soc}_n(S)$. -/
theorem mem_upperSocleSeries_succ_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {n : ℕ} {a : S} :
    a ∈ upperSocleSeries S hD (n + 1) ↔
      ∀ b : S, braceDot a b ∈ upperSocleSeries S hD n ∧
        AddInverseSemigroup.addComm a b ∈ upperSocleSeries S hD n := by
  rw [upperSocleSeries_succ, mem_idealComap, mk_mem_socle_iff]

@[simp, grind =] theorem upperSocleSeries_one (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    upperSocleSeries S hD 1 = socle S hD := by
  ext a
  rw [mem_upperSocleSeries_succ_iff, upperSocleSeries_zero, mem_socle_iff_braceDot hD]
  refine forall_congr' fun b ↦ and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : -(a + b) + (b + a) ∈ (⊥ : WeakLeftBrace.Ideal S) :=
      (neg_add_swap_eq_neg_addComm a b).symm ▸ (⊥ : WeakLeftBrace.Ideal S).neg_mem h
    have hid : AddInverseSemigroup.idem (a + b) = AddInverseSemigroup.idem (b + a) := by
      rw [WeakLeftBrace.idem_add, WeakLeftBrace.idem_add]
      exact AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.idem_mem_idempotents a) (AddInverseSemigroup.idem_mem_idempotents b)
    exact ideal_eq_of_mk_bot_eq hD
      ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD (⊥ : WeakLeftBrace.Ideal S)).mpr ⟨hid, hmem⟩)
  · have hmem : -AddInverseSemigroup.addComm a b ∈ (⊥ : WeakLeftBrace.Ideal S) := by
      rw [← neg_add_swap_eq_neg_addComm, h, ← WeakLeftBrace.idem_eq_neg_add]
      exact (⊥ : WeakLeftBrace.Ideal S).idempotent_mem (add_idem_mem_mul_idem (b + a))
    simpa only [AddInverseSemigroup.neg_neg] using (⊥ : WeakLeftBrace.Ideal S).neg_mem hmem

/-- Step monotonicity $\mathrm{Soc}_n(S) \le \mathrm{Soc}_{n+1}(S)$. -/
theorem le_upperSocleSeries_succ {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (n : ℕ) :
    upperSocleSeries S hD n ≤ upperSocleSeries S hD (n + 1) := fun _ ha ↦ by
  rw [upperSocleSeries_succ, mem_idealComap]
  refine (socle _ _).idempotent_mem ?_
  rwa [← WeakLeftBraceHom.mem_ker (WeakLeftBrace.Ideal.Quotient.mk hD (upperSocleSeries S hD n)),
    WeakLeftBrace.Ideal.Quotient.ker_mk]

/-- Monotonicity of `upperSocleSeries S hD`. -/
theorem upperSocleSeries_mono {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    Monotone (upperSocleSeries S hD) :=
  monotone_nat_of_le_succ (le_upperSocleSeries_succ hD)

private lemma hom_map_addComm {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (a b : S) :
    f (AddInverseSemigroup.addComm a b) = AddInverseSemigroup.addComm (f a) (f b) :=
  AddInverseSemigroup.map_addComm f.toAddHom a b

private theorem comap_upperSocleSeries_quotient {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (k d : ℕ) :
    idealComap (WeakLeftBrace.Ideal.Quotient.mk hD (upperSocleSeries S hD k))
        (upperSocleSeries (WeakLeftBrace.Ideal.Quotient hD (upperSocleSeries S hD k))
          (WeakLeftBrace.Ideal.Quotient.isDual hD (upperSocleSeries S hD k)) d) =
      upperSocleSeries S hD (k + d) := by
  induction d with
  | zero =>
    ext a
    rw [Nat.add_zero, upperSocleSeries_zero, mem_idealComap, WeakLeftBrace.Ideal.mem_bot,
      ← WeakLeftBraceHom.mem_ker (WeakLeftBrace.Ideal.Quotient.mk hD _),
      WeakLeftBrace.Ideal.Quotient.ker_mk]
  | succ d ih =>
    ext a
    rw [← add_assoc k d 1, mem_idealComap, mem_upperSocleSeries_succ_iff,
      mem_upperSocleSeries_succ_iff]
    refine ⟨fun h b ↦ ?_, fun h y ↦ ?_⟩
    · have hb := h (WeakLeftBrace.Ideal.Quotient.mk hD (upperSocleSeries S hD k) b)
      rw [← WeakLeftBraceHom.map_braceDot, ← hom_map_addComm] at hb
      exact ⟨ih ▸ (mem_idealComap _ _).mpr hb.1, ih ▸ (mem_idealComap _ _).mpr hb.2⟩
    · obtain ⟨b, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD (upperSocleSeries S hD k) y
      have hb := h b; rw [← ih, mem_idealComap, mem_idealComap] at hb
      rwa [← WeakLeftBraceHom.map_braceDot, ← hom_map_addComm]

/-- An **$s$-series** (or **left annihilator series**, `arXiv.tex:997-1003`) of length `m` on $S$:
an ascending chain of ideals $E(S) = I_0 \le I_1 \le \dots \le I_m = S$ with
$I_{j+1} / I_j \le \mathrm{Soc}(S / I_j)$. -/
def IsSSeries (S : Type*) [WeakLeftBrace S] (hD : IsDual S) (m : ℕ)
    (I : Fin (m + 1) → WeakLeftBrace.Ideal S) : Prop :=
  I 0 = ⊥ ∧ I ⟨m, Nat.lt_succ_self m⟩ = ⊤ ∧ Monotone I ∧
    ∀ j : Fin m,
      idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD (I j.castSucc)) (I j.succ) ≤
        socle (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
          (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc))

/-- Definitional unfolding of `IsSSeries`. -/
theorem isSSeries_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) (m : ℕ)
    (I : Fin (m + 1) → WeakLeftBrace.Ideal S) :
    IsSSeries S hD m I =
      (I 0 = ⊥ ∧ I ⟨m, Nat.lt_succ_self m⟩ = ⊤ ∧ Monotone I ∧
        ∀ j : Fin m,
          idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD (I j.castSucc)) (I j.succ) ≤
            socle (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
              (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc))) := by rfl

/-- Characterization of `IsSSeries`. -/
@[simp, grind =] theorem isSSeries_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {m : ℕ}
    {I : Fin (m + 1) → WeakLeftBrace.Ideal S} :
    IsSSeries S hD m I ↔
      I 0 = ⊥ ∧ I ⟨m, Nat.lt_succ_self m⟩ = ⊤ ∧ Monotone I ∧
        ∀ j : Fin m,
          idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD (I j.castSucc)) (I j.succ) ≤
            socle (WeakLeftBrace.Ideal.Quotient hD (I j.castSucc))
              (WeakLeftBrace.Ideal.Quotient.isDual hD (I j.castSucc)) := Iff.rfl

private lemma isSSeries_le_upperSocleSeries {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {m : ℕ} {I : Fin (m + 1) → WeakLeftBrace.Ideal S} (hI : IsSSeries S hD m I) (k : ℕ)
    (hk : k ≤ m) :
    I ⟨k, Nat.lt_succ_of_le hk⟩ ≤ upperSocleSeries S hD k := by
  induction k with
  | zero => change I 0 ≤ ⊥; rw [hI.1]
  | succ k ih =>
    let j : Fin m := ⟨k, hk⟩
    have ihk : I j.castSucc ≤ upperSocleSeries S hD k := ih (Nat.le_of_lt hk)
    intro a ha
    have hsoc := (mk_mem_socle_iff hD (I j.castSucc)).mp
      (hI.2.2.2 j ((mem_idealMap _ _).mpr ⟨a, ha, rfl⟩))
    rw [mem_upperSocleSeries_succ_iff]
    exact fun b ↦ ⟨ihk (hsoc b).1, ihk (hsoc b).2⟩

private lemma upperSocleSeries_isSSeries {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {n : ℕ}
    (hn : upperSocleSeries S hD n = ⊤) :
    IsSSeries S hD n (fun i ↦ upperSocleSeries S hD i.val) := by
  refine ⟨upperSocleSeries_zero S hD, hn, fun _ _ hij ↦ upperSocleSeries_mono hD hij,
    fun j _ hy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := (mem_idealMap _ _).mp hy
  dsimp only at ha; rwa [Fin.val_succ, upperSocleSeries_succ, mem_idealComap] at ha

/-- Equivalence between admitting an $s$-series and termination of `upperSocleSeries` at `⊤`
(`arXiv.tex:1007`). -/
theorem exists_isSSeries_iff (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    (∃ (m : ℕ) (I : Fin (m + 1) → WeakLeftBrace.Ideal S), IsSSeries S hD m I) ↔
      ∃ n : ℕ, upperSocleSeries S hD n = ⊤ :=
  ⟨fun ⟨m, _, hI⟩ ↦ ⟨m, top_le_iff.mp (hI.2.1 ▸ isSSeries_le_upperSocleSeries hD hI m le_rfl)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, _, upperSocleSeries_isSSeries hD hn⟩⟩

/-- Positive-integer variant of `exists_isSSeries_iff` (`arXiv.tex:1007`). -/
theorem exists_isSSeries_iff_pos (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    (∃ (m : ℕ) (I : Fin (m + 1) → WeakLeftBrace.Ideal S), IsSSeries S hD m I) ↔
      ∃ n : ℕ, 1 ≤ n ∧ upperSocleSeries S hD n = ⊤ := by
  rw [exists_isSSeries_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨1, le_rfl, top_le_iff.mp (hn ▸ upperSocleSeries_mono hD (Nat.zero_le 1))⟩
  · exact ⟨n, hpos, hn⟩

/-- A dual weak brace $S$ is **left annihilator nilpotent** (`arXiv.tex:1009-1010`) if
`upperSocleSeries S hD n = ⊤` for some $n \in \mathbb{N}$ (equivalently, if it admits an
$s$-series). -/
def IsLeftAnnihilatorNilpotent (S : Type*) [WeakLeftBrace S] (hD : IsDual S) : Prop :=
  ∃ n : ℕ, upperSocleSeries S hD n = ⊤

/-- Definitional unfolding of `IsLeftAnnihilatorNilpotent`. -/
theorem isLeftAnnihilatorNilpotent_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    IsLeftAnnihilatorNilpotent S hD = (∃ n : ℕ, upperSocleSeries S hD n = ⊤) := by rfl

/-- Characterization of `IsLeftAnnihilatorNilpotent`. -/
@[simp, grind =] theorem isLeftAnnihilatorNilpotent_iff (S : Type*) [WeakLeftBrace S]
    (hD : IsDual S) :
    IsLeftAnnihilatorNilpotent S hD ↔ ∃ n : ℕ, upperSocleSeries S hD n = ⊤ := Iff.rfl

/-- `IsLeftAnnihilatorNilpotent S hD` holds iff $S$ admits an $s$-series. -/
theorem isLeftAnnihilatorNilpotent_iff_exists_isSSeries (S : Type*) [WeakLeftBrace S]
    (hD : IsDual S) :
    IsLeftAnnihilatorNilpotent S hD ↔
      ∃ (m : ℕ) (I : Fin (m + 1) → WeakLeftBrace.Ideal S), IsSSeries S hD m I :=
  (exists_isSSeries_iff S hD).symm

/-- The **left annihilator nilpotency index** of $S$ (`arXiv.tex:1011`): the smallest
non-negative integer $n$ such that $\mathrm{Soc}_n(S) = S$. -/
noncomputable def leftAnnihilatorNilpotencyIndex (S : Type*) [WeakLeftBrace S]
    (hD : IsDual S) : ℕ :=
  sInf {n : ℕ | upperSocleSeries S hD n = ⊤}

/-- Definitional unfolding of `leftAnnihilatorNilpotencyIndex`. -/
theorem leftAnnihilatorNilpotencyIndex_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    leftAnnihilatorNilpotencyIndex S hD = sInf {n : ℕ | upperSocleSeries S hD n = ⊤} := by rfl

/-- At `leftAnnihilatorNilpotencyIndex S hD`, the ascending socle series reaches `⊤`. -/
theorem upperSocleSeries_leftAnnihilatorNilpotencyIndex {S : Type*} [WeakLeftBrace S]
    {hD : IsDual S} (h : IsLeftAnnihilatorNilpotent S hD) :
    upperSocleSeries S hD (leftAnnihilatorNilpotencyIndex S hD) = ⊤ := by
  obtain ⟨n, hn⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | upperSocleSeries S hD k = ⊤}) ⟨n, hn⟩

private lemma equiv_map_addComm {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (a b : S) :
    e (AddInverseSemigroup.addComm a b) = AddInverseSemigroup.addComm (e a) (e b) := by
  rw [← WeakLeftBraceEquiv.toWeakLeftBraceHom_apply e, hom_map_addComm,
    WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, WeakLeftBraceEquiv.toWeakLeftBraceHom_apply]

private lemma idealOrderIsoOfEquiv_upperSocleSeries {S T : Type*} [WeakLeftBrace S]
    [WeakLeftBrace T] (e : WeakLeftBraceEquiv S T) (hDS : IsDual S) (hDT : IsDual T) (n : ℕ) :
    idealOrderIsoOfEquiv e (upperSocleSeries S hDS n) = upperSocleSeries T hDT n := by
  induction n with
  | zero =>
    ext y
    rw [upperSocleSeries_zero, upperSocleSeries_zero, mem_idealOrderIsoOfEquiv_iff,
      WeakLeftBrace.Ideal.mem_bot, WeakLeftBrace.Ideal.mem_bot,
      InverseSemigroup.mem_idempotents_iff, InverseSemigroup.mem_idempotents_iff]
    exact ⟨fun hy ↦ by have h1 := congrArg e hy; rwa [e.map_mul, e.apply_symm_apply] at h1,
      fun hy ↦ by rw [← e.symm.map_mul, hy]⟩
  | succ n ih =>
    ext y
    rw [mem_idealOrderIsoOfEquiv_iff, mem_upperSocleSeries_succ_iff,
      mem_upperSocleSeries_succ_iff]
    refine ⟨fun h b ↦ ?_, fun h x ↦ ?_⟩
    · have hb := h (e.symm b)
      rwa [← ih, mem_idealOrderIsoOfEquiv_iff, mem_idealOrderIsoOfEquiv_iff,
        WeakLeftBraceEquiv.map_braceDot, equiv_map_addComm]
    · have hx := h (e x)
      rwa [← ih, mem_idealOrderIsoOfEquiv_iff, mem_idealOrderIsoOfEquiv_iff,
        WeakLeftBraceEquiv.map_braceDot, equiv_map_addComm, e.symm_apply_apply] at hx

private lemma upperSocleSeries_eq_top_congr {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (hDS : IsDual S) (hDT : IsDual T) (n : ℕ) :
    upperSocleSeries S hDS n = ⊤ ↔ upperSocleSeries T hDT n = ⊤ := by
  rw [← idealOrderIsoOfEquiv_upperSocleSeries e hDS hDT n]
  exact ⟨fun h ↦ h ▸ (idealOrderIsoOfEquiv e).map_top,
    fun h ↦ (idealOrderIsoOfEquiv e).injective (h.trans (idealOrderIsoOfEquiv e).map_top.symm)⟩

/-- Equivalence invariance of `IsLeftAnnihilatorNilpotent`. -/
theorem isLeftAnnihilatorNilpotent_congr {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (hDS : IsDual S) (hDT : IsDual T) :
    IsLeftAnnihilatorNilpotent S hDS ↔ IsLeftAnnihilatorNilpotent T hDT :=
  exists_congr fun n ↦ upperSocleSeries_eq_top_congr e hDS hDT n

/-- Equivalence invariance of `leftAnnihilatorNilpotencyIndex`. -/
theorem leftAnnihilatorNilpotencyIndex_congr {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (hDS : IsDual S) (hDT : IsDual T) :
    leftAnnihilatorNilpotencyIndex S hDS = leftAnnihilatorNilpotencyIndex T hDT := by
  simp only [leftAnnihilatorNilpotencyIndex_def]
  congr 1; ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, upperSocleSeries_eq_top_congr e hDS hDT n]

end UpperSocleAndSSeries

/-! ### 4. Left Annihilator Nilpotency Implies Right Nilpotency (`prop_right_nilp`) -/

section PropRightNilp

/-- Inductive inclusion $S^{(k+1)} \subseteq I_{m-k}$ along an $s$-series
$E(S) = I_0 \le I_1 \le \dots \le I_m = S$ (`arXiv.tex:1023-1027`). -/
theorem rightPowerAux_le_of_isSSeries {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {m : ℕ}
    {I : Fin (m + 1) → WeakLeftBrace.Ideal S} (hI : IsSSeries S hD m I) (k : ℕ) (hk : k ≤ m) :
    rightPowerAux S k ⊆ (I ⟨m - k, Nat.lt_succ_of_le (Nat.sub_le m k)⟩ : Set S) := by
  induction k with
  | zero =>
    rw [rightPowerAux_zero]; change Set.univ ⊆ (I ⟨m, Nat.lt_succ_self m⟩ : Set S)
    rw [hI.2.1, WeakLeftBrace.Ideal.coe_top]
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    let j : Fin m := ⟨m - (k + 1), by omega⟩
    have hj_succ : (⟨m - k, Nat.lt_succ_of_le (Nat.sub_le m k)⟩ : Fin (m + 1)) = j.succ := by
      ext; change m - k = m - (k + 1) + 1; omega
    have hj_cast : (⟨m - (k + 1), Nat.lt_succ_of_le (Nat.sub_le m (k + 1))⟩ : Fin (m + 1)) =
        j.castSucc := rfl
    rw [rightPowerAux_succ, hj_cast]
    refine (dotClosure_mono (hj_succ ▸ ihk) Set.Subset.rfl).trans
      ((dotClosure_subset_iff (isAddInverseSubsemigroup_ideal (I j.castSucc))).mpr fun a ha b _ ↦
        ?_)
    have hmap : WeakLeftBrace.Ideal.Quotient.mk hD (I j.castSucc) a ∈
        idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD (I j.castSucc)) (I j.succ) :=
      (mem_idealMap _ _).mpr ⟨a, ha, rfl⟩
    exact ((mk_mem_socle_iff hD (I j.castSucc)).mp (hI.2.2.2 j hmap) b).1

/-- Exact right-power vanishing along an $s$-series (`arXiv.tex:1027`): $S^{(m+1)} = E(S)$. -/
theorem rightPower_succ_eq_idempotents_of_isSSeries {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {m : ℕ} {I : Fin (m + 1) → WeakLeftBrace.Ideal S} (hI : IsSSeries S hD m I) :
    rightPower S (m + 1) = InverseSemigroup.idempotents S := by
  refine Set.Subset.antisymm ?_ (idempotents_subset_rightPower S (m + 1))
  rw [rightPower_add_one]
  have hle := rightPowerAux_le_of_isSSeries hD hI m le_rfl
  have h0 : (⟨m - m, Nat.lt_succ_of_le (Nat.sub_le m m)⟩ : Fin (m + 1)) = 0 := by
    ext; exact Nat.sub_self m
  rwa [h0, hI.1, WeakLeftBrace.Ideal.coe_bot] at hle

/-- Proposition `prop_right_nilp` (`arXiv.tex:1020-1028`): every left annihilator nilpotent dual
weak brace is right nilpotent. -/
theorem isRightNilpotent_of_isLeftAnnihilatorNilpotent {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (h : IsLeftAnnihilatorNilpotent S hD) : IsRightNilpotent S := by
  obtain ⟨m, I, hI⟩ := (isLeftAnnihilatorNilpotent_iff_exists_isSSeries S hD).mp h
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · refine (isRightNilpotent_iff S).mpr ⟨1, le_rfl, Set.Subset.antisymm ?_
      (idempotents_subset_rightPower S 1)⟩
    have hbot : (⊥ : WeakLeftBrace.Ideal S) = ⊤ := hI.1.symm.trans hI.2.1
    rw [rightPower_one, ← WeakLeftBrace.Ideal.coe_top (S := S), ← hbot,
      WeakLeftBrace.Ideal.coe_bot]
  · exact (isRightNilpotent_iff_exists_succ S).mpr
      ⟨m, hpos, rightPower_succ_eq_idempotents_of_isSSeries hD hI⟩

/-- Right nilpotency index is bounded above by the left annihilator nilpotency index when
$1 \le \mathrm{index}(S)$ (`arXiv.tex:1027`). -/
theorem rightNilpotencyIndex_le_of_isLeftAnnihilatorNilpotent {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (h : IsLeftAnnihilatorNilpotent S hD)
    (hpos : 1 ≤ leftAnnihilatorNilpotencyIndex S hD) :
    rightNilpotencyIndex S ≤ leftAnnihilatorNilpotencyIndex S hD :=
  Nat.sInf_le ⟨hpos, rightPower_succ_eq_idempotents_of_isSSeries hD
    (upperSocleSeries_isSSeries hD (upperSocleSeries_leftAnnihilatorNilpotencyIndex h))⟩

end PropRightNilp

/-! ### 5. Nilpotent Clifford Case (`arXiv.tex:1037-1042`) -/

section NilpotentCliffordEquivalence

private theorem upperSocleSeries_mul_eq_top_of_rightPower_eq_idempotents (c m : ℕ) :
    ∀ {S : Type*} [WeakLeftBrace S] (hD : IsDual S),
      rightPower S (m + 1) = InverseSemigroup.idempotents S →
      AddInverseSemigroup.lowerCentralSeries S c ⊆ AddInverseSemigroup.idempotents S →
      upperSocleSeries S hD (m * c) = ⊤ := by
  induction m with
  | zero =>
    intro S _ hD hr _
    rw [Nat.zero_mul, upperSocleSeries_zero, eq_top_iff]
    intro a _
    rw [WeakLeftBrace.Ideal.mem_bot, ← hr, rightPower_add_one, rightPowerAux_zero]
    exact Set.mem_univ a
  | succ m ih =>
    intro S _ hD hr hc
    let I : WeakLeftBrace.Ideal S := rightPowerIdeal hD (m + 1)
    have hI_dot : ∀ u ∈ I, ∀ b : S, braceDot u b ∈ InverseSemigroup.idempotents S :=
      fun u hu b ↦ by
        have hu' : u ∈ rightPower S (m + 1) := (mem_rightPowerIdeal_iff hD (m + 1)).mp hu
        rw [← hr, rightPower_succ (Nat.succ_pos m)]
        exact braceDot_mem_dotClosure hu' (Set.mem_univ b)
    let chain : ℕ → Set S :=
      Nat.rec (I : Set S) fun _ H ↦ AddInverseSemigroup.addCommClosure H Set.univ
    have hchain_le_I : ∀ j : ℕ, chain j ⊆ (I : Set S) := fun j ↦ by
      induction j with
      | zero => exact Set.Subset.rfl
      | succ j ihj =>
        refine (addCommClosure_subset_iff (isAddInverseSubsemigroup_ideal I)).mpr
          fun u hu b _ ↦ ?_
        have heq : AddInverseSemigroup.addComm u b = -u + (-b + u + b) := by
          simp only [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
            add_assoc]
        exact heq ▸ I.add_mem (I.neg_mem (ihj hu)) (I.add_conj_mem (ihj hu) b)
    have hchain_le_lcs : ∀ j : ℕ, chain j ⊆ AddInverseSemigroup.lowerCentralSeries S j :=
      fun j ↦ by
        induction j with
        | zero => rw [AddInverseSemigroup.lowerCentralSeries_zero]; exact Set.subset_univ _
        | succ j ihj =>
          rw [AddInverseSemigroup.lowerCentralSeries_succ]
          exact addCommClosure_mono ihj Set.Subset.rfl
    have hchain_soc : ∀ k ≤ c, chain (c - k) ⊆ (upperSocleSeries S hD k : Set S) := by
      intro k hk
      induction k with
      | zero =>
        rw [Nat.sub_zero, upperSocleSeries_zero, WeakLeftBrace.Ideal.coe_bot,
          ← WeakLeftBrace.idempotents_add_eq_mul]
        exact (hchain_le_lcs c).trans hc
      | succ k ihk =>
        have hsub : c - (k + 1) + 1 = c - k := by omega
        intro x hx; rw [SetLike.mem_coe, mem_upperSocleSeries_succ_iff]
        refine fun b ↦ ⟨(upperSocleSeries S hD k).idempotent_mem (hI_dot x (hchain_le_I _ hx) b),
          ihk (Nat.le_of_succ_le hk) (hsub ▸ addComm_mem_addCommClosure hx (Set.mem_univ b))⟩
    have hI_le_soc : I ≤ upperSocleSeries S hD c := fun x hx ↦ by
      have h0 := hchain_soc c le_rfl; rw [Nat.sub_self] at h0; exact h0 hx
    let J := upperSocleSeries S hD c
    let Q := WeakLeftBrace.Ideal.Quotient hD J
    let q := WeakLeftBrace.Ideal.Quotient.mk hD J
    have hq_surj : Function.Surjective q := WeakLeftBrace.Ideal.Quotient.mk_surjective hD J
    have hQ_right : rightPower Q (m + 1) = InverseSemigroup.idempotents Q := by
      refine Set.Subset.antisymm ?_ (idempotents_subset_rightPower Q (m + 1))
      rw [← image_rightPower hq_surj (m + 1)]
      rintro _ ⟨x, hx, rfl⟩
      rw [← WeakLeftBraceHom.mem_ker q, WeakLeftBrace.Ideal.Quotient.ker_mk]; exact hI_le_soc hx
    have hQ_lcs : AddInverseSemigroup.lowerCentralSeries Q c ⊆
        AddInverseSemigroup.idempotents Q := by
      rw [← image_addLowerCentralSeries q.toAddHom hq_surj c]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ InverseSemigroup.idempotents S := by
        rw [← WeakLeftBrace.idempotents_add_eq_mul]; exact hc hx
      rw [WeakLeftBrace.idempotents_add_eq_mul]
      change q x ∈ InverseSemigroup.idempotents Q
      rw [InverseSemigroup.mem_idempotents_iff, ← q.map_mul,
        InverseSemigroup.mem_idempotents_iff.mp hx']
    have hcomap := comap_upperSocleSeries_quotient hD c (m * c)
    rw [ih (WeakLeftBrace.Ideal.Quotient.isDual hD J) hQ_right hQ_lcs] at hcomap
    have hadd : c + m * c = (m + 1) * c := by ring
    rw [← hadd, ← hcomap]; ext a; simp [mem_idealComap]

/-- Converse direction of Proposition (`arXiv.tex:1037-1042`): a right nilpotent dual weak brace
whose additive semigroup $(S, +)$ is a nilpotent Clifford semigroup is left annihilator nilpotent.
-/
theorem isLeftAnnihilatorNilpotent_of_isRightNilpotent_of_isNilpotentClifford {S : Type*}
    [WeakLeftBrace S] (hD : IsDual S) (hNil : AddInverseSemigroup.IsNilpotentClifford S)
    (hR : IsRightNilpotent S) : IsLeftAnnihilatorNilpotent S hD := by
  obtain ⟨m, hm, hr⟩ := (isRightNilpotent_iff S).mp hR
  obtain ⟨_, c, hc⟩ := (AddInverseSemigroup.isNilpotentClifford_iff S).mp hNil
  have hm' : rightPower S ((m - 1) + 1) = InverseSemigroup.idempotents S := by
    rwa [Nat.sub_add_cancel hm]
  exact ⟨(m - 1) * c,
    upperSocleSeries_mul_eq_top_of_rightPower_eq_idempotents c (m - 1) hD hm' hc⟩

/-- Proposition (`arXiv.tex:1037-1042`): if $S$ is a dual weak brace such that $(S, +)$ is a
nilpotent Clifford semigroup, then $S$ is right nilpotent if and only if $S$ is left annihilator
nilpotent. -/
theorem isRightNilpotent_iff_isLeftAnnihilatorNilpotent_of_isNilpotentClifford {S : Type*}
    [WeakLeftBrace S] (hD : IsDual S) (hNil : AddInverseSemigroup.IsNilpotentClifford S) :
    IsRightNilpotent S ↔ IsLeftAnnihilatorNilpotent S hD :=
  ⟨isLeftAnnihilatorNilpotent_of_isRightNilpotent_of_isNilpotentClifford hD hNil,
    isRightNilpotent_of_isLeftAnnihilatorNilpotent hD⟩

end NilpotentCliffordEquivalence

/-! ### 6. Strong Semilattices, `lemma.sock`, `pro_right_balpha`, Counterexample & Repair -/

section StrongSemilatticeSocle

private lemma mem_ideal_addComm_iff {A : Type*} [SkewLeftBrace A] (I : SkewLeftBrace.Ideal A)
    {a : A} :
    (∀ b : A, a + b - a - b ∈ I) ↔ ∀ b : A, AddInverseSemigroup.addComm a b ∈ I := by
  have heq : ∀ b : A,
      AddInverseSemigroup.addComm a b = -a + (-(a + (-b) - a - (-b))) + a := fun b ↦ by
    simp only [AddInverseSemigroup.addComm_def, _root_.sub_eq_add_neg, _root_.neg_add_rev,
      _root_.neg_neg, add_assoc]
    rw [_root_.neg_add_cancel, _root_.add_zero]
  have heq2 : ∀ b : A,
      -(a + (-b) - a - (-b)) = a + AddInverseSemigroup.addComm a b + (-a) := fun b ↦ by
    simp only [AddInverseSemigroup.addComm_def, _root_.sub_eq_add_neg, _root_.neg_add_rev,
      _root_.neg_neg, add_assoc]
    rw [← add_assoc a (-a), _root_.add_neg_cancel, _root_.zero_add]
  refine ⟨fun h b ↦ heq b ▸ by
      simpa only [_root_.neg_neg] using I.add_conj_mem (neg_mem (h (-b))) (-a),
    fun h b ↦ ?_⟩
  have h1 : -(a + b - a - b) ∈ I := by
    have h2 := heq2 (-b); rw [_root_.neg_neg] at h2
    exact h2 ▸ I.add_conj_mem (h (-b)) a
  simpa only [_root_.neg_neg] using neg_mem h1

private lemma strongSemilattice_addComm_mk {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    {α γ : Y} (a : B α) (b : B γ) :
    AddInverseSemigroup.addComm (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ⟨γ, b⟩ =
      ⟨α ⊓ γ, AddInverseSemigroup.addComm (ℬ.map inf_le_left a) (ℬ.map inf_le_right b)⟩ := by
  rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.addComm_def]
  have hidx : (-(⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) - ⟨γ, b⟩ + ⟨α, a⟩ + ⟨γ, b⟩).idx =
      α ⊓ γ := by
    simp only [WeakLeftBrace.StrongSemilattice.add_idx, WeakLeftBrace.StrongSemilattice.sub_idx,
      WeakLeftBrace.StrongSemilattice.neg_idx]
    exact le_antisymm (inf_le_of_left_le (inf_le_of_left_le le_rfl))
      (le_inf (le_inf (le_inf inf_le_left inf_le_right) inf_le_left) inf_le_right)
  refine WeakLeftBrace.StrongSemilattice.ext hidx ?_
  rw [WeakLeftBrace.StrongSemilattice.add_val, WeakLeftBrace.StrongSemilattice.add_val,
    WeakLeftBrace.StrongSemilattice.sub_val, WeakLeftBrace.StrongSemilattice.neg_val]
  simp only [map_add, _root_.map_neg, ℬ.map_comp, AddInverseSemigroup.sub_eq_add_neg]
  have hop : ∀ {β₁ β₂ : Y} (h : β₁ = β₂) {x₁ y₁ z₁ w₁ : B β₁} {x₂ y₂ z₂ w₂ : B β₂},
      HEq x₁ x₂ → HEq y₁ y₂ → HEq z₁ z₂ → HEq w₁ w₂ →
      HEq (x₁ + -y₁ + z₁ + w₁) (x₂ + -y₂ + z₂ + w₂) := by
    rintro _ _ rfl _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  have hneg : ∀ {β₁ β₂ : Y} (h : β₁ = β₂) {x₁ : B β₁} {x₂ : B β₂},
      HEq x₁ x₂ → HEq (-x₁) (-x₂) := by rintro _ _ rfl _ _ rfl; rfl
  have hmap : ∀ {δ β₁ β₂ : Y} (h : β₁ = β₂) (h₁ : β₁ ≤ δ) (h₂ : β₂ ≤ δ) (u : B δ),
      HEq (ℬ.map h₁ u) (ℬ.map h₂ u) := fun h _ _ _ ↦ by subst h; rfl
  exact hop hidx (hneg hidx (hmap hidx _ _ a)) (hmap hidx _ _ b) (hmap hidx _ _ a)
    (hmap hidx _ _ b)

private lemma map_skew_addComm {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (f : SkewLeftBraceHom A B) (a b : A) :
    f (AddInverseSemigroup.addComm a b) = AddInverseSemigroup.addComm (f a) (f b) :=
  AddInverseSemigroup.map_addComm f.toAddMonoidHom.toAddHom a b

private lemma strongSemilattice_mk_heq_of_le {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (op : ∀ γ, B γ → B γ → B γ) {α β : Y} (hle : β ≤ α) (a : B α) (b : B β) :
    (⟨α ⊓ β, op (α ⊓ β) (ℬ.map inf_le_left a) (ℬ.map inf_le_right b)⟩ :
        WeakLeftBrace.StrongSemilattice ℬ) =
      ⟨β, op β (ℬ.map hle a) b⟩ := by
  have heq_idx : α ⊓ β = β := inf_eq_right.mpr hle
  refine WeakLeftBrace.StrongSemilattice.ext heq_idx ?_
  have hst : ∀ {γ : Y} (hγ : γ = β) (h₁ : γ ≤ α) (h₂ : γ ≤ β),
      HEq (op γ (ℬ.map h₁ a) (ℬ.map h₂ b)) (op β (ℬ.map hle a) b) := by
    rintro _ rfl h₁ h₂; rw [ℬ.map_refl]
  exact hst heq_idx inf_le_left inf_le_right

/-- Exact fiberwise characterization of `upperSocleSeries` on `StrongSemilattice ℬ`:
$\langle \alpha, a \rangle \in \mathrm{Soc}_k(\mathcal{S}) \iff
\forall \beta \le \alpha,\; \phi_{\alpha,\beta}(a) \in \mathrm{Soc}_k(B_\beta)$. -/
theorem mem_upperSocleSeries_strongSemilattice_iff {Y : Type*} [SemilatticeInf Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (k : ℕ) {α : Y} {a : B α} :
    (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈
        upperSocleSeries (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ) k ↔
      ∀ ⦃β : Y⦄ (h : β ≤ α), ℬ.map h a ∈ SkewLeftBrace.upperSocleSeries (B β) k := by
  induction k generalizing α a with
  | zero =>
    rw [upperSocleSeries_zero, WeakLeftBrace.Ideal.mem_bot,
      WeakLeftBrace.StrongSemilattice.mem_idempotents_iff]
    simp only [SkewLeftBrace.upperSocleSeries_zero, SkewLeftBrace.Ideal.mem_bot,
      ← SkewLeftBrace.one_eq_zero]
    exact ⟨fun ha β h ↦ by rw [ha, (ℬ.map h).map_one],
      fun h ↦ by have h0 := h le_rfl; rwa [ℬ.map_refl] at h0⟩
  | succ k ih =>
    rw [mem_upperSocleSeries_succ_iff]
    refine ⟨fun h β hle ↦ ?_, fun h ⟨γ, b⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [SkewLeftBrace.mem_upperSocleSeries_succ_iff, mem_ideal_addComm_iff]
      refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
      · have hb := (h ⟨β, b⟩).1
        rw [StrongSemilattice.braceDot_mk,
          strongSemilattice_mk_heq_of_le ℬ (fun _ ↦ SkewLeftBrace.star) hle a b] at hb
        have h0 := (ih.mp hb) le_rfl; rwa [ℬ.map_refl] at h0
      · have hb := (h ⟨β, b⟩).2
        rw [strongSemilattice_addComm_mk,
          strongSemilattice_mk_heq_of_le ℬ (fun _ ↦ AddInverseSemigroup.addComm) hle a b] at hb
        have h0 := (ih.mp hb) le_rfl; rwa [ℬ.map_refl] at h0
    · rw [StrongSemilattice.braceDot_mk]
      refine ih.mpr fun β hβ ↦ ?_
      rw [(ℬ.map hβ).map_star, ℬ.map_comp, ℬ.map_comp]
      exact (SkewLeftBrace.mem_upperSocleSeries_succ_iff.mp
        (h (hβ.trans inf_le_left))).1 (ℬ.map (hβ.trans inf_le_right) b)
    · rw [strongSemilattice_addComm_mk]
      refine ih.mpr fun β hβ ↦ ?_
      rw [map_skew_addComm, ℬ.map_comp, ℬ.map_comp]
      exact (mem_ideal_addComm_iff _).mp (SkewLeftBrace.mem_upperSocleSeries_succ_iff.mp
        (h (hβ.trans inf_le_left))).2 (ℬ.map (hβ.trans inf_le_right) b)

/-- Lemma `lemma.sock` (`arXiv.tex:1048-1054`): for every $\alpha \in Y$ and $k \in \mathbb{N}$,
$B_\alpha \cap \mathrm{Soc}_k(S) \subseteq \mathrm{Soc}_k(B_\alpha)$. -/
theorem lemma_sock {Y : Type*} [SemilatticeInf Y] {B : Y → Type*} [∀ α, SkewLeftBrace (B α)]
    (ℬ : StrongSemilatticeBundle Y B) (k : ℕ) {α : Y} {a : B α}
    (ha : (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈
      upperSocleSeries (WeakLeftBrace.StrongSemilattice ℬ)
        (WeakLeftBrace.StrongSemilattice.isDual ℬ) k) :
    a ∈ SkewLeftBrace.upperSocleSeries (B α) k := by
  have h0 := (mem_upperSocleSeries_strongSemilattice_iff ℬ k).mp ha le_rfl
  rwa [ℬ.map_refl] at h0

/-- Left annihilator nilpotency index `sInf {k : ℕ | SkewLeftBrace.upperSocleSeries A k = ⊤}` of a
skew left brace $A$. -/
noncomputable def skewSocleNilpotencyIndex (A : Type*) [SkewLeftBrace A] : ℕ :=
  sInf {k : ℕ | SkewLeftBrace.upperSocleSeries A k = ⊤}

/-- Definitional unfolding of `skewSocleNilpotencyIndex`. -/
theorem skewSocleNilpotencyIndex_def (A : Type*) [SkewLeftBrace A] :
    skewSocleNilpotencyIndex A = sInf {k : ℕ | SkewLeftBrace.upperSocleSeries A k = ⊤} := by rfl

/-- When `SkewLeftBrace.IsSocleNilpotent A`, `upperSocleSeries A` reaches `⊤` at
`skewSocleNilpotencyIndex A`. -/
theorem upperSocleSeries_skewSocleNilpotencyIndex {A : Type*} [SkewLeftBrace A]
    (h : SkewLeftBrace.IsSocleNilpotent A) :
    SkewLeftBrace.upperSocleSeries A (skewSocleNilpotencyIndex A) = ⊤ := by
  obtain ⟨n, hn⟩ := (SkewLeftBrace.isSocleNilpotent_iff A).mp h
  exact Nat.sInf_mem (s := {k : ℕ | SkewLeftBrace.upperSocleSeries A k = ⊤}) ⟨n, hn⟩

/-- Forward direction of `pro_right_balpha` (`arXiv.tex:1058-1059`): if
$S = [Y; B_\alpha; \phi_{\alpha,\beta}]$ is left annihilator nilpotent of index $n$, then every
fiber $B_\alpha$ is socle nilpotent of index $\le n$. -/
theorem pro_right_balpha_forward {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (h : IsLeftAnnihilatorNilpotent (WeakLeftBrace.StrongSemilattice ℬ)
      (WeakLeftBrace.StrongSemilattice.isDual ℬ)) :
    ∀ α : Y, SkewLeftBrace.IsSocleNilpotent (B α) ∧
      skewSocleNilpotencyIndex (B α) ≤
        leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ) := fun α ↦ by
  let n := leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
    (WeakLeftBrace.StrongSemilattice.isDual ℬ)
  have htop : SkewLeftBrace.upperSocleSeries (B α) n = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ lemma_sock ℬ n
      ((upperSocleSeries_leftAnnihilatorNilpotencyIndex h) ▸
        WeakLeftBrace.Ideal.mem_top (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ))
  exact ⟨(SkewLeftBrace.isSocleNilpotent_iff (B α)).mpr ⟨n, htop⟩, Nat.sInf_le htop⟩

private lemma trivialSkewLeftBrace_additive_addComm_toMul {G : Type*} [Group G]
    (x y : TrivialSkewLeftBrace (Additive G)) :
    (x + y - x - y).toAdd.toMul = ⁅x.toAdd.toMul, y.toAdd.toMul⁆ := by
  simp only [TrivialSkewLeftBrace.toAdd_sub, TrivialSkewLeftBrace.toAdd_add, toMul_sub, toMul_add,
    div_eq_mul_inv, commutatorElement_def]

private lemma mem_upperSocleSeries_trivialSkewLeftBrace_additive_iff {G : Type*} [Group G]
    (k : ℕ) (x : TrivialSkewLeftBrace (Additive G)) :
    x ∈ SkewLeftBrace.upperSocleSeries (TrivialSkewLeftBrace (Additive G)) k ↔
      x.toAdd.toMul ∈ Subgroup.upperCentralSeries G k := by
  induction k generalizing x with
  | zero =>
    rw [SkewLeftBrace.upperSocleSeries_zero, Subgroup.upperCentralSeries_zero,
      SkewLeftBrace.Ideal.mem_bot, Subgroup.mem_bot]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ TrivialSkewLeftBrace.ext (Additive.toMul.injective h)⟩
  | succ k ih =>
    rw [SkewLeftBrace.mem_upperSocleSeries_succ_iff, Subgroup.mem_upperCentralSeries_succ_iff]
    refine ⟨fun h g ↦ ?_, fun h ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · have hy := (ih _).mp (h.2 (TrivialSkewLeftBrace.ofAdd (Additive.ofMul g)))
      rwa [trivialSkewLeftBrace_additive_addComm_toMul] at hy
    · rw [SkewLeftBrace.isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial x y]
      exact zero_mem _
    · refine (ih _).mpr ?_
      rw [trivialSkewLeftBrace_additive_addComm_toMul]; exact h y.toAdd.toMul

private lemma upperSocleSeries_trivialSkewLeftBrace_additive_eq_top_iff {G : Type*} [Group G]
    (k : ℕ) :
    SkewLeftBrace.upperSocleSeries (TrivialSkewLeftBrace (Additive G)) k = ⊤ ↔
      (⊤ : Subgroup G).lowerCentralSeries k = ⊥ := by
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, eq_top_iff, eq_top_iff]
  exact ⟨fun h g _ ↦ (mem_upperSocleSeries_trivialSkewLeftBrace_additive_iff k
      (TrivialSkewLeftBrace.ofAdd (Additive.ofMul g))).mp (h trivial),
    fun h x _ ↦ (mem_upperSocleSeries_trivialSkewLeftBrace_additive_iff k x).mpr (h trivial)⟩

private lemma dihedral_r_pow_two_mem_lowerCentralSeries (m j : ℕ) :
    DihedralGroup.r ((2 : ZMod m) ^ j) ∈
      (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries j := by
  induction j with
  | zero => rw [Subgroup.lowerCentralSeries_zero]; exact Subgroup.mem_top _
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    have hcomm : ⁅DihedralGroup.r ((2 : ZMod m) ^ j), DihedralGroup.sr 0⁆ =
        DihedralGroup.r ((2 : ZMod m) ^ (j + 1)) := by
      rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, pow_succ']
      congr 1; ring
    exact hcomm ▸ Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)

private lemma dihedral_two_pow_lowerCentralSeries_ne_bot (n : ℕ) :
    (⊤ : Subgroup (DihedralGroup (2 ^ (n + 1)))).lowerCentralSeries n ≠ ⊥ := fun hbot ↦ by
  have hmem : DihedralGroup.r ((2 : ZMod (2 ^ (n + 1))) ^ n) = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ dihedral_r_pow_two_mem_lowerCentralSeries (2 ^ (n + 1)) n)
  rw [DihedralGroup.one_def] at hmem
  have hzero : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by
    simpa [Nat.cast_pow] using DihedralGroup.r.inj hmem
  have hle : 2 ^ (n + 1) ≤ 2 ^ n :=
    Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff (2 ^ n) (2 ^ (n + 1))).mp hzero)
  have hpow : 0 < 2 ^ n := by positivity
  have hlt : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
  omega

private lemma dihedral_two_pow_isNilpotent (n : ℕ) :
    Group.IsNilpotent (DihedralGroup (2 ^ (n + 1))) := by
  have hp : IsPGroup 2 (DihedralGroup (2 ^ (n + 1))) :=
    IsPGroup.of_card (n := n + 2) (by rw [DihedralGroup.nat_card]; ring)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hp.isNilpotent

private abbrev DihedralBrace (n : ℕ) :=
  TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1))))

private def dihedralZeroHom (α β : ℕ) :
    SkewLeftBraceHom (DihedralBrace α) (DihedralBrace β) where
  toFun _ := 0
  map_zero' := rfl
  map_add' _ _ := (add_zero _).symm
  map_one' := SkewLeftBrace.one_eq_zero.symm
  map_mul' _ _ := (SkewLeftBrace.zero_mul (0 : DihedralBrace β)).symm

private def dihedralMap (α β : ℕ) : SkewLeftBraceHom (DihedralBrace α) (DihedralBrace β) :=
  if h : α = β then h ▸ SkewLeftBraceHom.id _ else dihedralZeroHom α β

private lemma dihedralMap_refl (α : ℕ) (x : DihedralBrace α) : dihedralMap α α x = x := by
  rw [dihedralMap]; split_ifs with h <;> [rfl; exact (h rfl).elim]

private lemma dihedralMap_of_ne {α β : ℕ} (h : α ≠ β) (x : DihedralBrace α) :
    dihedralMap α β x = 0 := by
  rw [dihedralMap]; split_ifs with h' <;> [exact (h h').elim; rfl]

/-- Counterexample bundle over $(\mathbb{N}, \min)$ with fibers
$B_n = \mathrm{TrivialSkewLeftBrace}(\mathrm{Additive}(D_{2^{n+1}}))$ and zero connecting maps
for $m < n$ (repairing the unbounded-index gap in `pro_right_balpha`, `arXiv.tex:1060-1061`). -/
def dihedralCounterexampleBundle :
    StrongSemilatticeBundle ℕ
      (fun n ↦ TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1))))) where
  map {α β} _ := dihedralMap α β
  map_refl α x := dihedralMap_refl α x
  map_comp {α β γ} h₁ h₂ x := by
    by_cases hαβ : α = β
    · subst hαβ; rw [dihedralMap_refl]
    · by_cases hβγ : β = γ
      · subst hβγ; rw [dihedralMap_refl]
      · rw [dihedralMap_of_ne hαβ, dihedralMap_of_ne (by omega : α ≠ γ),
          (dihedralMap β γ).map_zero]

/-- Evaluation of `dihedralCounterexampleBundle.map` for strict inequality `β < α`. -/
theorem dihedralCounterexampleBundle_map_of_lt {α β : ℕ} (h : β < α)
    (x : TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (α + 1))))) :
    dihedralCounterexampleBundle.map h.le x = 0 :=
  dihedralMap_of_ne h.ne' x

/-- Counterexample refuting the unqualified converse of `pro_right_balpha`
(`arXiv.tex:1060-1061`): over $Y = (\mathbb{N}, \min)$ with
$B_n = \mathrm{TrivialSkewLeftBrace}(\mathrm{Additive}(D_{2^{n+1}}))$ and zero connecting maps
for $m < n$, every $B_n$ is socle nilpotent with index $> n$, yet the indices are unbounded and
`StrongSemilattice dihedralCounterexampleBundle` is not left annihilator nilpotent. -/
theorem pro_right_balpha_infinite_counterexample :
    (∀ (α β : ℕ) (h : β < α)
        (x : TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (α + 1))))),
        dihedralCounterexampleBundle.map h.le x = 0) ∧
      (∀ n : ℕ,
        SkewLeftBrace.IsSocleNilpotent
            (TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1))))) ∧
          n < skewSocleNilpotencyIndex
            (TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1)))))) ∧
      ¬ BddAbove (Set.range fun n : ℕ ↦ skewSocleNilpotencyIndex
        (TrivialSkewLeftBrace (Additive (DihedralGroup (2 ^ (n + 1)))))) ∧
      ¬ IsLeftAnnihilatorNilpotent
        (WeakLeftBrace.StrongSemilattice dihedralCounterexampleBundle)
        (WeakLeftBrace.StrongSemilattice.isDual dihedralCounterexampleBundle) := by
  have hfib : ∀ n : ℕ,
      SkewLeftBrace.IsSocleNilpotent (DihedralBrace n) ∧
        n < skewSocleNilpotencyIndex (DihedralBrace n) := fun n ↦ by
    obtain ⟨k, hk⟩ :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mp (dihedral_two_pow_isNilpotent n)
    have hsoc : SkewLeftBrace.IsSocleNilpotent (DihedralBrace n) :=
      (SkewLeftBrace.isSocleNilpotent_iff _).mpr
        ⟨k, (upperSocleSeries_trivialSkewLeftBrace_additive_eq_top_iff k).mpr hk⟩
    refine ⟨hsoc, by_contra fun hle ↦ dihedral_two_pow_lowerCentralSeries_ne_bot n <|
      (upperSocleSeries_trivialSkewLeftBrace_additive_eq_top_iff n).mp <| top_le_iff.mp <|
        (upperSocleSeries_skewSocleNilpotencyIndex hsoc) ▸
          SkewLeftBrace.upperSocleSeries_mono (Nat.le_of_not_lt hle)⟩
  dsimp only [DihedralBrace] at hfib
  refine ⟨fun _ _ h x ↦ dihedralCounterexampleBundle_map_of_lt h x, hfib, fun ⟨M, hM⟩ ↦ ?_,
    fun hNil ↦ ?_⟩
  · have h1 := hM ⟨M, rfl⟩; have h2 := (hfib M).2; dsimp only at h1; omega
  · let S := WeakLeftBrace.StrongSemilattice dihedralCounterexampleBundle
    let hDS := WeakLeftBrace.StrongSemilattice.isDual dihedralCounterexampleBundle
    have hle := (pro_right_balpha_forward dihedralCounterexampleBundle hNil
      (leftAnnihilatorNilpotencyIndex S hDS)).2
    have hgt := (hfib (leftAnnihilatorNilpotencyIndex S hDS)).2
    dsimp only [S, hDS] at hle hgt; omega

/-- Sharp repair of the converse of `pro_right_balpha` (`arXiv.tex:1060-1061`) when $Y$ is
nonempty and the fiber indices are bounded above: $S = [Y; B_\alpha; \phi_{\alpha,\beta}]$ is
left annihilator nilpotent of index $\sup_{\alpha \in Y} k_\alpha = \max_{\alpha \in Y} k_\alpha$.
-/
theorem pro_right_balpha_converse_of_bddAbove {Y : Type*} [SemilatticeInf Y] [Nonempty Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hSoc : ∀ α : Y, SkewLeftBrace.IsSocleNilpotent (B α))
    (hBdd : BddAbove (Set.range fun α ↦ skewSocleNilpotencyIndex (B α))) :
    IsLeftAnnihilatorNilpotent (WeakLeftBrace.StrongSemilattice ℬ)
        (WeakLeftBrace.StrongSemilattice.isDual ℬ) ∧
      leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ) =
        sSup (Set.range fun α ↦ skewSocleNilpotencyIndex (B α)) ∧
      (∀ α : Y, skewSocleNilpotencyIndex (B α) ≤
        leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ)) ∧
      ∃ α : Y, skewSocleNilpotencyIndex (B α) =
        leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ) := by
  let S := WeakLeftBrace.StrongSemilattice ℬ
  let hDS := WeakLeftBrace.StrongSemilattice.isDual ℬ
  let k : Y → ℕ := fun α ↦ skewSocleNilpotencyIndex (B α)
  let M : ℕ := sSup (Set.range k)
  obtain ⟨α₀, hα₀⟩ := Nat.sSup_mem (Set.range_nonempty k) hBdd
  have hS_top : upperSocleSeries S hDS M = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨α, a⟩ _
    refine (mem_upperSocleSeries_strongSemilattice_iff ℬ M).mpr fun β _ ↦ ?_
    have hβ_M : SkewLeftBrace.upperSocleSeries (B β) M = ⊤ :=
      top_le_iff.mp (upperSocleSeries_skewSocleNilpotencyIndex (hSoc β) ▸
        SkewLeftBrace.upperSocleSeries_mono (le_csSup hBdd (Set.mem_range_self β)))
    rw [hβ_M]; exact SkewLeftBrace.Ideal.mem_top _
  have hNil : IsLeftAnnihilatorNilpotent S hDS := ⟨M, hS_top⟩
  have h_fwd := pro_right_balpha_forward ℬ hNil
  have hidx_ge : M ≤ leftAnnihilatorNilpotencyIndex S hDS :=
    calc M = k α₀ := hα₀.symm
      _ ≤ _ := (h_fwd α₀).2
  have hidx_eq : leftAnnihilatorNilpotencyIndex S hDS = M :=
    le_antisymm (Nat.sInf_le hS_top) hidx_ge
  exact ⟨hNil, hidx_eq, fun α ↦ (h_fwd α).2, α₀, hα₀.trans hidx_eq.symm⟩

/-- Sharp finite-semilattice equivalence for `pro_right_balpha` (`arXiv.tex:1058-1061`): when $Y$
is finite and nonempty, $S = [Y; B_\alpha; \phi_{\alpha,\beta}]$ is left annihilator nilpotent iff
every fiber $B_\alpha$ is socle nilpotent, with index equal to $\max_{\alpha \in Y} k_\alpha$. -/
theorem pro_right_balpha_of_finite {Y : Type*} [SemilatticeInf Y] [Finite Y] [Nonempty Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    IsLeftAnnihilatorNilpotent (WeakLeftBrace.StrongSemilattice ℬ)
        (WeakLeftBrace.StrongSemilattice.isDual ℬ) ↔
      ∀ α : Y, SkewLeftBrace.IsSocleNilpotent (B α) :=
  ⟨fun h α ↦ (pro_right_balpha_forward ℬ h α).1, fun hSoc ↦
    (pro_right_balpha_converse_of_bddAbove ℬ hSoc (Set.finite_range _).bddAbove).1⟩

/-- Exact maximum-index formula for `pro_right_balpha` over finite nonempty semilattices $Y$. -/
theorem pro_right_balpha_index_of_finite {Y : Type*} [SemilatticeInf Y] [Finite Y] [Nonempty Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hSoc : ∀ α : Y, SkewLeftBrace.IsSocleNilpotent (B α)) :
    leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
        (WeakLeftBrace.StrongSemilattice.isDual ℬ) =
      sSup (Set.range fun α ↦ skewSocleNilpotencyIndex (B α)) ∧
      (∀ α : Y, skewSocleNilpotencyIndex (B α) ≤
        leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ)) ∧
      ∃ α : Y, skewSocleNilpotencyIndex (B α) =
        leftAnnihilatorNilpotencyIndex (WeakLeftBrace.StrongSemilattice ℬ)
          (WeakLeftBrace.StrongSemilattice.isDual ℬ) :=
  (pro_right_balpha_converse_of_bddAbove ℬ hSoc ((Set.finite_range _).bddAbove)).2

end StrongSemilatticeSocle

end Papers.arxiv_2307_03540
