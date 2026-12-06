module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Zalán Molnár, Alexa
   Gopaulsingh, "Distinguishing colorings, proper colorings, and covering properties without the
   Axiom of Choice", arXiv:2309.06116, https://arxiv.org/abs/2309.06116, DOI:
   https://doi.org/10.26493/1855-3974.3233.185. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06116.CardinalAndFinite
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.Data.Nat.Pairing

/-!
# Section 2 and Section 4: Countable Choice Equivalences and Unions of Finite Sets

Equivalences among countable choice principles ($\mathsf{AC}_{\mathrm{fin}}^\omega$,
$\mathsf{PAC}_{\mathrm{fin}}^\omega$, $\mathsf{AC}_{k \times \mathrm{fin}}^\omega$,
$\mathsf{PAC}_{k \times \mathrm{fin}}^\omega$ for $k \ge 2$, and countable unions of finite sets)
and Dedekind-finiteness of $\bigcup_{n \in \omega} A_n$ without partial choice, from Sections 2
and 4 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper
colorings, and covering properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved in
an arbitrary transitive $\mathsf{ZF}$ model under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U x : ZFSet.{u}}

/-! ### 0. Internal Definability Combinators and Choice-Free ZF Helpers -/

private lemma vecCons_comp_succ {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsDefTerm (M : ZFClass.{u}) (k : ℕ) (t : (Fin k → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (k + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma isDefTerm_var {k : ℕ} (i : Fin k) : IsDefTerm M k (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma isDefTerm_const {k : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) :
    IsDefTerm M k (fun _ ↦ c) := ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsDefTerm.lift {k : ℕ} {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t) :
    IsDefTerm M (k + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin k ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsDefTerm.atVar {k : ℕ} {t : (Fin 1 → M) → ZFSet.{u}}
    (ht : IsDefTerm M 1 t) (i : Fin k) : IsDefTerm M k (fun xs ↦ t ![xs i]) :=
  ⟨fun xs ↦ ht.1 ![xs i], (ht.2.relabel ![0, i.succ]).congr fun xs ↦ by
    rw [show (xs ∘ ![0, i.succ]) ∘ Fin.succ = ![xs i.succ] from
      funext fun j ↦ Subsingleton.elim j 0 ▸ rfl]; rfl⟩

private lemma IsDefTerm.eq {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs = t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and ht₂.2)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsDefTerm.mem {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_comp_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsDefTerm.pair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) :
    IsDefTerm M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_comp_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDefTerm.succ (hM : M.IsZFModel) {k : ℕ} {t : (Fin k → M) → ZFSet.{u}}
    (ht : IsDefTerm M k t) : IsDefTerm M k (fun xs ↦ insert (t xs) (t xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.succ_mem (ht.1 xs),
    (ZFClass.IsDef.ex (ht.lift.2.and
      ((ZFClass.zfDef_isInsert.toIsDef hM).relabel ![0, 0, 1]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        vecCons_comp_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht.1 (xs ∘ Fin.succ)⟩, rfl, h⟩, fun ⟨_, h1, hi⟩ ↦ h1 ▸ hi⟩⟩

private lemma IsDefTerm.isFunc (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ t₃ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) (ht₃ : IsDefTerm M k t₃) :
    ZFClass.IsDef M k (fun xs ↦ ZFSet.IsFunc (t₁ xs) (t₂ xs) (t₃ xs)) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex (ht₂.lift.2.and
    (ZFClass.IsDef.ex (ht₃.lift.lift.2.and
      ((ZFClass.zfDef_isFunc.toIsDef hM).relabel ![2, 1, 0]))))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      vecCons_comp_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, ⟨_, ht₃.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, _, h3, hf⟩ ↦ h1 ▸ h2 ▸ h3 ▸ hf⟩

private lemma IsDefTerm.ball (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t)
    {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((isDefTerm_var 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma IsDefTerm.bex (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t)
    {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((isDefTerm_var 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma sep_mem_of_isDef (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private lemma IsDefTerm.sep (hM : M.IsZFModel) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t)
    {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    IsDefTerm M k (fun xs ↦ (t xs).sep (P xs)) :=
  let hmem : ∀ xs, (t xs).sep (P xs) ∈ M := fun xs ↦ hM.sep_mem_param (ht.1 xs) (P := P) hP xs
  ⟨hmem, hM.isTransitiveClass.isDef_eq_of_mem_iff (Q := fun xs z ↦ z ∈ t xs ∧ P xs z)
    hmem (((isDefTerm_var 0).mem ht.lift).and hP) fun _ _ ↦ ZFSet.mem_sep⟩

private lemma mem_sep_pair_iff {A B : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ B) : ZFSet.pair x y ∈
      (A.prod B).sep (fun p ↦ ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b ∧ R a b) ↔ R x y :=
  ZFSet.mem_sep.trans ⟨fun ⟨_, _, _, _, _, hp, hR⟩ ↦
      let ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; hR,
    fun hR ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩, x, hx, y, hy, rfl, hR⟩⟩

private lemma sep_graph_mem (hM : M.IsZFModel) {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ZFClass.IsDef M 2 (fun xs ↦ R (xs 1).1 (xs 0).1)) :
    (A.prod B).sep (fun p ↦ ∃ x ∈ A, ∃ y ∈ B, p = ZFSet.pair x y ∧ R x y) ∈ M :=
  sep_mem_of_isDef hM (hM.isRudimentaryClosed.prod_mem hAM hBM) <|
    (isDefTerm_const hAM).bex hM.isTransitiveClass <|
    (isDefTerm_const hBM).bex hM.isTransitiveClass <|
      ((isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))).and
        ((hR.relabel ![0, 1]).congr fun _ ↦ Iff.rfl)

private lemma exists_func_of_isDefTerm (hM : M.IsZFModel) {A B : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) {t : (Fin 1 → M) → ZFSet.{u}} (ht : IsDefTerm M 1 t)
    (hmem : ∀ x : M, x.1 ∈ A → t ![x] ∈ B) :
    ∃ f ∈ M, ZFSet.IsFunc A B f ∧ ∀ (x : M), x.1 ∈ A → ∀ w,
      (ZFSet.pair x.1 w ∈ f ↔ w = t ![x]) := by
  let f := (A.prod B).sep (fun p ↦ ∃ a : M, a.1 ∈ A ∧ p = ZFSet.pair a.1 (t ![a]))
  have hfM : f ∈ M := sep_mem_of_isDef hM (hM.isRudimentaryClosed.prod_mem hAM hBM) <|
    ZFClass.IsDef.ex <| ((isDefTerm_var 0).mem (isDefTerm_const hAM)).and <|
      (isDefTerm_var 1).eq ((isDefTerm_var 0).pair hM (ht.atVar 0))
  have hiff : ∀ (x : M), x.1 ∈ A → ∀ w, ZFSet.pair x.1 w ∈ f ↔ w = t ![x] := fun x hx w ↦ by
    rw [ZFSet.mem_sep]
    refine ⟨fun ⟨_, a, _, hp⟩ ↦ ?_, fun hw ↦
      ⟨hw ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hmem x hx⟩, x, hx, congrArg (ZFSet.pair x.1) hw⟩⟩
    obtain ⟨hxEq, hwEq⟩ := ZFSet.pair_injective hp
    exact hwEq.trans (congrArg (fun z : M ↦ t ![z]) (Subtype.ext hxEq.symm))
  exact ⟨f, hfM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦
    let x : M := ⟨a, hM.isTransitiveClass.mem_of_mem hAM ha⟩
    ⟨t ![x], (hiff x ha _).mpr rfl, fun w hw ↦ (hiff x ha w).mp hw⟩⟩, hiff⟩

private noncomputable def natZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private lemma natZF_injective : Function.Injective natZF.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma natZF_mem_omega (n : ℕ) : natZF.{u} n ∈ ZFSet.omega.{u} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, natZF, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private lemma mem_omega_iff_natZF {z : ZFSet.{u}} :
    z ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, z = natZF n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨_, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

private lemma insert_natZF (n : ℕ) :
    insert (natZF.{u} n) (natZF n) = natZF (n + 1) := by
  simp [natZF, Nat.cast_add, Nat.cast_one]

private lemma mem_natZF_iff {m n : ℕ} : natZF.{u} m ∈ natZF.{u} n ↔ m < n := by
  rw [natZF, natZF, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

private lemma mem_insert_natZF_iff {m n : ℕ} :
    natZF.{u} m ∈ insert (natZF n) (natZF n) ↔ m ≤ n := by
  rw [insert_natZF, mem_natZF_iff, Nat.lt_succ_iff]

private noncomputable def finEquivNatZF (n : ℕ) : Fin n ≃ ↥(natZF.{u} n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨natZF i.1, mem_natZF_iff.mpr i.2⟩)
    ⟨fun _ _ h ↦ Fin.ext (natZF_injective (congrArg Subtype.val h)),
      fun ⟨_, hz⟩ ↦ let ⟨_, hβ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hz
        let ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
        ⟨⟨k, Nat.cast_lt.mp (hk ▸ hβ)⟩, Subtype.ext (hk ▸ hEq)⟩⟩

private noncomputable def equivOfIsZFBijection {A B f : ZFSet.{u}}
    (hf : ZFSet.IsZFBijection A B f) : ↥A ≃ ↥B :=
  Equiv.ofBijective (zfFuncToMap hf.1)
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hf.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (zfFuncToMap hf.1 x₁).1
        (pair_zfFuncToMap_mem hf.1 x₁) (by rw [h]; exact pair_zfFuncToMap_mem hf.1 x₂)),
      fun y ↦ let ⟨a, ha, hay⟩ := hf.2.2 y.1 y.2
        ⟨⟨a, ha⟩, (zfFuncToMap_eq_iff hf.1 ⟨a, ha⟩ y).mpr hay⟩⟩

private lemma dom_eq_of_isFunc_eq {D₁ D₂ U₁ U₂ s : ZFSet.{u}}
    (h₁ : ZFSet.IsFunc D₁ U₁ s) (h₂ : ZFSet.IsFunc D₂ U₂ s) : D₁ = D₂ := by
  ext z
  exact ⟨fun hz ↦ let ⟨y, hzy, _⟩ := h₁.2 z hz; (ZFSet.pair_mem_prod.mp (h₂.1 hzy)).1,
    fun hz ↦ let ⟨y, hzy, _⟩ := h₂.2 z hz; (ZFSet.pair_mem_prod.mp (h₁.1 hzy)).1⟩

private noncomputable def equivProd {A B : ZFSet.{u}} : ↥(A.prod B) ≃ ↥A × ↥B where
  toFun p :=
    let ha := ZFSet.mem_prod.mp p.2
    (⟨Classical.choose ha, (Classical.choose_spec ha).1⟩,
     ⟨Classical.choose (Classical.choose_spec ha).2,
      (Classical.choose_spec (Classical.choose_spec ha).2).1⟩)
  invFun q := ⟨ZFSet.pair q.1.1 q.2.1, ZFSet.pair_mem_prod.mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv p := Subtype.ext <|
    let h1 := Classical.choose_spec (ZFSet.mem_prod.mp p.2)
    (Classical.choose_spec h1.2).2.symm
  right_inv q := by
    have h1 := Classical.choose_spec (ZFSet.mem_prod.mp
      (ZFSet.pair_mem_prod.mpr ⟨q.1.2, q.2.2⟩))
    have h2 := Classical.choose_spec h1.2
    obtain ⟨ha, hb⟩ := ZFSet.pair_injective h2.2
    exact Prod.ext (Subtype.ext ha.symm) (Subtype.ext hb.symm)

private noncomputable def equivProdSingleton (a b : ZFSet.{u}) : ↥(a.prod {b}) ≃ ↥a :=
  equivProd.trans (Equiv.ofBijective Prod.fst
    ⟨fun p₁ p₂ h ↦ Prod.ext h (Subtype.ext
        ((ZFSet.mem_singleton.mp p₁.2.2).trans (ZFSet.mem_singleton.mp p₂.2.2).symm)),
      fun x ↦ ⟨(x, ⟨b, ZFSet.mem_singleton.mpr rfl⟩), rfl⟩⟩)

private lemma empty_notMem_zfRange {I U fam : ZFSet.{u}} (hfam : ZFSet.IsFunc I U fam)
    (hne : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) : (∅ : ZFSet.{u}) ∉ zfRange fam :=
  fun h0 ↦ let ⟨i, hi0⟩ := mem_zfRange.mp h0
    hne i (ZFSet.pair_mem_prod.mp (hfam.1 hi0)).1 ∅ hi0 rfl

private lemma infinite_of_equipotent_omega (h : Equipotent M ZFSet.omega.{u} x) : Infinite ↥x :=
  let ⟨_, _, hf⟩ := equipotent_iff.mp h
  have _ : Infinite ↥ZFSet.omega.{u} := Infinite.of_injective
    (fun n : ℕ ↦ (⟨natZF n, natZF_mem_omega n⟩ : ↥ZFSet.omega))
    fun _ _ heq ↦ natZF_injective (congrArg Subtype.val heq)
  Infinite.of_injective _ (equivOfIsZFBijection hf).injective

private lemma indexed_partial_choice_of_hasPartialChoiceFunc (hM : M.IsZFModel)
    {I U fam : ZFSet.{u}} (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hp : HasPartialChoiceFunc M (zfRange fam)) :
    ∃ J ∈ M, J ⊆ I ∧ Infinite ↥J ∧ ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
      ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨y, hyM, hyR, hyInf, hc⟩ := hasPartialChoiceFunc_iff.mp hp
  obtain ⟨c, hcM, hcfn, hcmem⟩ := hasChoiceFunc_iff.mp hc
  let J := I.sep (fun i ↦ ∃ A ∈ y, ZFSet.pair i A ∈ fam)
  have hJM : J ∈ M := sep_mem_of_isDef hM hIM <| (isDefTerm_const hyM).bex htr <|
    ((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)
  have hJI : J ⊆ I := ZFSet.sep_subset
  have hJInf : Infinite ↥J := by
    have _ : Infinite ↥y := hyInf
    refine Infinite.of_injective (fun A : ↥y ↦
        let hA := mem_zfRange.mp (hyR A.2)
        ⟨Classical.choose hA, ZFSet.mem_sep.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hfam.1 (Classical.choose_spec hA))).1,
            A.1, A.2, Classical.choose_spec hA⟩⟩) fun A₁ A₂ h ↦ Subtype.ext ?_
    have h1 := Classical.choose_spec (mem_zfRange.mp (hyR A₁.2))
    have h2 := Classical.choose_spec (mem_zfRange.mp (hyR A₂.2))
    have hidx : Classical.choose (mem_zfRange.mp (hyR A₁.2)) =
        Classical.choose (mem_zfRange.mp (hyR A₂.2)) := congrArg Subtype.val h
    exact (hfam.2 _ (ZFSet.pair_mem_prod.mp (hfam.1 h1)).1).unique h1 (hidx ▸ h2)
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun i z ↦ ∃ A ∈ y, ZFSet.pair i A ∈ fam ∧ ZFSet.pair A z ∈ c
  let U' := (zfRange fam).sUnion; have hU'M : U' ∈ M := hrud.sUnion_mem (zfRange_mem hM hfamM)
  let g := (J.prod U').sep (fun p ↦ ∃ i ∈ J, ∃ z ∈ U', p = ZFSet.pair i z ∧ Rg i z)
  have hgM : g ∈ M := sep_graph_mem hM hJM hU'M (R := Rg) <| (isDefTerm_const hyM).bex htr <|
    (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and
    (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hcM))
  refine ⟨J, hJM, hJI, hJInf, g, hgM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun i hi ↦ ?_⟩,
    fun i hi A z hiA hiz ↦ ?_⟩
  · obtain ⟨A, hAy, hiA⟩ := (ZFSet.mem_sep.mp hi).2; obtain ⟨z, hAz, _⟩ := hcfn.2 A hAy
    have hzU' : z ∈ U' := ZFSet.mem_sUnion.mpr ⟨A, hyR hAy, hcmem A hAy z hAz⟩
    refine ⟨z, (mem_sep_pair_iff (R := Rg) hi hzU').mpr ⟨A, hAy, hiA, hAz⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨A', hA'y, hiA', hA'z'⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'
    exact (hcfn.2 A hAy).unique (((hfam.2 i (hJI hi)).unique hiA' hiA) ▸ hA'z') hAz
  · obtain ⟨A', hA'y, hiA', hA'z⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hiz).1).2).mp hiz
    exact ((hfam.2 i (hJI hi)).unique hiA' hiA) ▸ hcmem A' hA'y z hA'z

/-! ### 1. Indexed Disjoint-Family Characterizations for Countable Choice Variants -/

private lemma isZFBijection_zfRange_of_disjoint {I U fam : ZFSet.{u}}
    (hfam : ZFSet.IsFunc I U fam) (hne : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) :
    ZFSet.IsZFBijection I (zfRange fam) fam := by
  refine ⟨isFunc_zfRange_of_isFunc hfam, fun i₁ hi₁ i₂ hi₂ A h₁ h₂ ↦ ?_, fun A hA ↦
    let ⟨i, hiA⟩ := mem_zfRange.mp hA; ⟨i, (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1, hiA⟩⟩
  by_contra hne_idx
  have h0 := hdisj i₁ hi₁ i₂ hi₂ hne_idx A A h₁ h₂
  have hii : A ∩ A = A := by ext z; simp
  exact hne i₁ hi₁ A h₁ (hii ▸ h0)

private lemma disjointify_omega_family (hM : M.IsZFModel) (hxM : x ∈ M)
    (heqv : Equipotent M ZFSet.omega x) (h0x : (∅ : ZFSet.{u}) ∉ x) :
    ∃ e ∈ M, ∃ U ∈ M, ∃ fam ∈ M, ZFSet.IsZFBijection ZFSet.omega x e ∧
      ZFSet.IsFunc ZFSet.omega U fam ∧
      (∀ i ∈ ZFSet.omega, ∀ a ∈ x, ZFSet.pair i a ∈ e →
        ZFSet.pair i (a.prod {a}) ∈ fam) ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
        ∃ a ∈ x, ZFSet.pair i a ∈ e ∧ A = a.prod {a}) ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) ∧
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨e, heM, he⟩ := equipotent_iff.mp heqv
  let U := (x.sUnion.prod x).powerset.sep (· ∈ M)
  have hUM : U ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem (hrud.sUnion_mem hxM) hxM)
  have hdefPS : IsDefTerm M 1 (fun xs ↦ (xs 0).1.prod {(xs 0).1}) :=
    ⟨fun xs ↦ hrud.prod_mem (xs 0).2 (hrud.singleton_mem (xs 0).2),
      htr.isDef_eq_of_mem_iff (Q := fun xs q ↦ ∃ z ∈ (xs 0).1, q = ZFSet.pair z (xs 0).1)
        (fun xs ↦ hrud.prod_mem (xs 0).2 (hrud.singleton_mem (xs 0).2))
        ((isDefTerm_var 1).bex htr <| (isDefTerm_var 1).eq ((isDefTerm_var 0).pair hM
          (isDefTerm_var 2))) fun _ _ ↦ ⟨fun hq ↦
            let ⟨z, hza, _, hb, hqEq⟩ := ZFSet.mem_prod.mp hq
            ⟨z, hza, hqEq.trans (congrArg (ZFSet.pair z) (ZFSet.mem_singleton.mp hb))⟩,
          fun ⟨z, hza, hq⟩ ↦ hq ▸ ZFSet.pair_mem_prod.mpr ⟨hza, ZFSet.mem_singleton.mpr rfl⟩⟩⟩
  have hprod_mem_U : ∀ a ∈ x, a.prod {a} ∈ U := fun a ha ↦ ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_powerset.mpr fun q hq ↦ let ⟨z, hza, b, hb, hqEq⟩ := ZFSet.mem_prod.mp hq
        hqEq ▸ ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_sUnion.mpr ⟨a, ha, hza⟩, ZFSet.mem_singleton.mp hb ▸ ha⟩,
      hrud.prod_mem (htr.mem_of_mem hxM ha) (hrud.singleton_mem (htr.mem_of_mem hxM ha))⟩
  obtain ⟨ps, hpsM, hpsFn, hps_iff⟩ :=
    exists_func_of_isDefTerm hM hxM hUM hdefPS fun a ha ↦ hprod_mem_U a.1 ha
  let fam := ZFClass.zfComp ZFSet.omega U e ps
  have hfamM : fam ∈ M := hM.zfComp_mem hrud.omega_mem hxM hUM heM hpsM he.1.1
  have hfamFn : ZFSet.IsFunc ZFSet.omega U fam := ZFClass.zfComp_isFunc he.1 hpsFn
  have hfam_pair : ∀ i ∈ ZFSet.omega, ∀ a ∈ x, ZFSet.pair i a ∈ e →
      ZFSet.pair i (a.prod {a}) ∈ fam := fun i hi a ha hia ↦
    ZFClass.mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hi, hprod_mem_U a ha⟩,
      i, a, a.prod {a}, rfl, hia, (hps_iff ⟨a, htr.mem_of_mem hxM ha⟩ ha _).mpr rfl⟩
  have hfam_eq : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∃ a ∈ x, ZFSet.pair i a ∈ e ∧ A = a.prod {a} := fun _ _ A hiA ↦ by
    obtain ⟨_, _, a, _, hp, hia, haA⟩ := ZFClass.mem_zfComp_iff.mp hiA
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    have ha := (ZFSet.pair_mem_prod.mp (he.1.1 hia)).2
    exact ⟨a, ha, hia, (hps_iff ⟨a, htr.mem_of_mem hxM ha⟩ ha A).mp haA⟩
  refine ⟨e, heM, U, hUM, fam, hfamM, he, hfamFn, hfam_pair, hfam_eq,
    fun i hi A hiA h0 ↦ ?_, fun i hi j hj hij A B hiA hjB ↦ ?_⟩
  · obtain ⟨a, ha, _, rfl⟩ := hfam_eq i hi A hiA
    obtain ⟨z, hza⟩ := (ZFSet.eq_empty_or_nonempty a).resolve_left fun h ↦ h0x (h ▸ ha)
    exact ZFSet.notMem_empty _ (h0 ▸ ZFSet.pair_mem_prod.mpr ⟨hza, ZFSet.mem_singleton.mpr rfl⟩)
  · obtain ⟨a, _, hia, rfl⟩ := hfam_eq i hi A hiA; obtain ⟨b, _, hjb, rfl⟩ := hfam_eq j hj B hjB
    ext q; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hq₁, hq₂⟩
    obtain ⟨_, _, _, h1, rfl⟩ := ZFSet.mem_prod.mp hq₁
    obtain ⟨_, _, _, h2, hp⟩ := ZFSet.mem_prod.mp hq₂
    exact hij (he.2.1 i hi j hj b (((ZFSet.mem_singleton.mp h1).symm.trans
      ((ZFSet.pair_injective hp).2.trans (ZFSet.mem_singleton.mp h2))) ▸ hia) hjb)

private lemma choice_on_subfamily_of_disjointify (hM : M.IsZFModel) {y e fam J g : ZFSet.{u}}
    (hyM : y ∈ M) (hyx : y ⊆ x) (heM : e ∈ M) (he : ZFSet.IsZFBijection ZFSet.omega x e)
    (hJM : J ∈ M) (hJω : J ⊆ ZFSet.omega) (hgM : g ∈ M)
    (hg : ZFSet.IsFunc J (zfRange fam).sUnion g)
    (hfam_pair : ∀ i ∈ ZFSet.omega, ∀ a ∈ x, ZFSet.pair i a ∈ e →
      ZFSet.pair i (a.prod {a}) ∈ fam)
    (hgmem : ∀ i ∈ J, ∀ A z, ZFSet.pair i A ∈ fam → ZFSet.pair i z ∈ g → z ∈ A)
    (hy_cov : ∀ a ∈ y, ∃ i ∈ J, ZFSet.pair i a ∈ e) : HasChoiceFunc M y := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a z ↦
    ∃ i ∈ J, ZFSet.pair i a ∈ e ∧ ZFSet.pair i (ZFSet.pair z a) ∈ g
  let c := (y.prod y.sUnion).sep (fun p ↦ ∃ a ∈ y, ∃ z ∈ y.sUnion, p = ZFSet.pair a z ∧ R a z)
  have hcM : c ∈ M := sep_graph_mem hM hyM (hrud.sUnion_mem hyM) (R := R) <|
    (isDefTerm_const hJM).bex htr <|
      (((isDefTerm_var 0).pair hM (isDefTerm_var 2)).mem (isDefTerm_const heM)).and
      (((isDefTerm_var 0).pair hM ((isDefTerm_var 1).pair hM (isDefTerm_var 2))).mem
        (isDefTerm_const hgM))
  refine hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦ ?_⟩,
    fun a ha z haz ↦ ?_⟩
  · obtain ⟨i, hiJ, hia⟩ := hy_cov a ha; obtain ⟨q, hiq, _⟩ := hg.2 i hiJ
    obtain ⟨z, hza, b, hb, rfl⟩ := ZFSet.mem_prod.mp
      (hgmem i hiJ (a.prod {a}) q (hfam_pair i (hJω hiJ) a (hyx ha) hia) hiq)
    rw [ZFSet.mem_singleton.mp hb] at hiq
    refine ⟨z, (mem_sep_pair_iff (R := R) ha (ZFSet.mem_sUnion.mpr ⟨a, ha, hza⟩)).mpr
      ⟨i, hiJ, hia, hiq⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨i', hi'J, hi'a, hi'q⟩ := (mem_sep_pair_iff (R := R) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'
    exact (ZFSet.pair_injective ((hg.2 i hiJ).unique
      ((he.2.1 i' (hJω hi'J) i (hJω hiJ) a hi'a hia) ▸ hi'q) hiq)).1
  · obtain ⟨i, hiJ, hia, hiz⟩ := (mem_sep_pair_iff (R := R) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp haz).1).2).mp haz
    exact (ZFSet.pair_mem_prod.mp (hgmem i hiJ (a.prod {a}) _
      (hfam_pair i (hJω hiJ) a (hyx ha) hia) hiz)).1

private lemma countable_choice_iff_forall_disjoint_omega_family (hM : M.IsZFModel)
    {P : ZFSet.{u} → Prop} (hPin : ∀ {a b : ZFSet.{u}}, Nonempty (↥a ≃ ↥b) → P a → P b) :
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
        (∀ a ∈ x, P a) → HasChoiceFunc M x) ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → P A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ g ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam).sUnion g ∧
          ∀ i ∈ ZFSet.omega, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  let hrud := hM.isRudimentaryClosed
  refine ⟨fun hAC U fam hfamM hfam hne hP hdisj ↦ ?_, fun hdisj x hxM heqv h0x hPx ↦ ?_⟩
  · have hRM := zfRange_mem hM hfamM
    have hbij := isZFBijection_zfRange_of_disjoint hfam hne hdisj
    have hPR : ∀ A ∈ zfRange fam, P A := fun A hA ↦
      let ⟨i, hiA⟩ := mem_zfRange.mp hA; hP i (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1 A hiA
    obtain ⟨c, hcM, hcfn, hcmem⟩ := hasChoiceFunc_iff.mp (hAC _ hRM
      (equipotent_iff.mpr ⟨fam, hfamM, hbij⟩) (empty_notMem_zfRange hfam hne) hPR)
    refine ⟨ZFClass.zfComp ZFSet.omega (zfRange fam).sUnion fam c,
      hM.zfComp_mem hrud.omega_mem hRM (hrud.sUnion_mem hRM) hfamM hcM hbij.1.1,
      ZFClass.zfComp_isFunc hbij.1 hcfn, fun i hi A y hiA hiy ↦ ?_⟩
    obtain ⟨_, i', A', y', hp, hi'A', hA'y'⟩ := ZFClass.mem_zfComp_iff.mp hiy
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact ((hfam.2 i hi).unique hi'A' hiA) ▸ hcmem A' (mem_zfRange.mpr ⟨i, hi'A'⟩) y hA'y'
  · obtain ⟨e, heM, U, _, fam, hfamM, he, hfamFn, hfam_pair, hfam_eq, hne, hpdisj⟩ :=
      disjointify_omega_family hM hxM heqv h0x
    have hPfam : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → P A := fun i hi A hiA ↦
      let ⟨a, ha, _, hEq⟩ := hfam_eq i hi A hiA
      hEq ▸ hPin ⟨(equivProdSingleton a a).symm⟩ (hPx a ha)
    obtain ⟨g, hgM, hg, hgmem⟩ := hdisj U fam hfamM hfamFn hne hPfam hpdisj
    exact choice_on_subfamily_of_disjointify hM hxM (fun _ h ↦ h) heM he hrud.omega_mem
      (fun _ h ↦ h) hgM hg hfam_pair hgmem fun a ha ↦ he.2.2 a ha

private lemma partial_countable_choice_iff_forall_disjoint_omega_family (hM : M.IsZFModel)
    {P : ZFSet.{u} → Prop} (hPin : ∀ {a b : ZFSet.{u}}, Nonempty (↥a ≃ ↥b) → P a → P b) :
    (∀ x ∈ M, Equipotent M ZFSet.omega x → (∅ : ZFSet.{u}) ∉ x →
        (∀ a ∈ x, P a) → HasPartialChoiceFunc M x) ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → P A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
          ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
            ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ⟨fun hPAC U fam hfamM hfam hne hP hdisj ↦ ?_, fun hdisj x hxM heqv h0x hPx ↦ ?_⟩
  · have hRM := zfRange_mem hM hfamM
    have hbij := isZFBijection_zfRange_of_disjoint hfam hne hdisj
    have hPR : ∀ A ∈ zfRange fam, P A := fun A hA ↦
      let ⟨i, hiA⟩ := mem_zfRange.mp hA; hP i (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1 A hiA
    exact indexed_partial_choice_of_hasPartialChoiceFunc hM hrud.omega_mem hfamM hfam <|
      hPAC _ hRM (equipotent_iff.mpr ⟨fam, hfamM, hbij⟩) (empty_notMem_zfRange hfam hne) hPR
  · obtain ⟨e, heM, U, _, fam, hfamM, he, hfamFn, hfam_pair, hfam_eq, hne, hpdisj⟩ :=
      disjointify_omega_family hM hxM heqv h0x
    have hPfam : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → P A := fun i hi A hiA ↦
      let ⟨a, ha, _, hEq⟩ := hfam_eq i hi A hiA
      hEq ▸ hPin ⟨(equivProdSingleton a a).symm⟩ (hPx a ha)
    obtain ⟨J, hJM, hJω, hJInf, g, hgM, hg, hgmem⟩ := hdisj U fam hfamM hfamFn hne hPfam hpdisj
    let y := x.sep (fun a ↦ ∃ i ∈ J, ZFSet.pair i a ∈ e)
    have hyM : y ∈ M := sep_mem_of_isDef hM hxM <| (isDefTerm_const hJM).bex htr <|
      ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const heM)
    have hyx : y ⊆ x := ZFSet.sep_subset
    have hyInf : Infinite ↥y := by
      have _ : Infinite ↥J := hJInf
      refine Infinite.of_injective (fun j : ↥J ↦ ⟨(zfFuncToMap he.1 ⟨j.1, hJω j.2⟩).1,
        ZFSet.mem_sep.mpr ⟨(zfFuncToMap he.1 ⟨j.1, hJω j.2⟩).2, j.1, j.2,
          pair_zfFuncToMap_mem he.1 ⟨j.1, hJω j.2⟩⟩⟩) fun j₁ j₂ h ↦ Subtype.ext ?_
      exact he.2.1 j₁.1 (hJω j₁.2) j₂.1 (hJω j₂.2) (zfFuncToMap he.1 ⟨j₁.1, hJω j₁.2⟩).1
        (pair_zfFuncToMap_mem he.1 ⟨j₁.1, hJω j₁.2⟩)
        (congrArg Subtype.val h ▸ pair_zfFuncToMap_mem he.1 ⟨j₂.1, hJω j₂.2⟩)
    exact hasPartialChoiceFunc_iff.mpr ⟨y, hyM, hyx, hyInf,
      choice_on_subfamily_of_disjointify hM hyM hyx heM he hJM hJω hgM hg hfam_pair hgmem
        fun a ha ↦ (ZFSet.mem_sep.mp ha).2⟩

/-- Indexed disjoint-family characterization of $\mathsf{AC}_{\mathrm{fin}}^\omega$ in `M`. -/
theorem satisfiesCountableACFin_iff_forall_disjoint_omega_family (hM : M.IsZFModel) :
    SatisfiesCountableACFin M ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ g ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam).sUnion g ∧
          ∀ i ∈ ZFSet.omega, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  simpa only [satisfiesCountableACFin_iff] using
    countable_choice_iff_forall_disjoint_omega_family hM (P := fun a ↦ Finite ↥a)
      fun ⟨e⟩ hfin ↦ @Finite.of_equiv _ _ hfin e

/-- Indexed disjoint-family characterization of $\mathsf{PAC}_{\mathrm{fin}}^\omega$ in `M`. -/
theorem satisfiesPartialCountableACFin_iff_forall_disjoint_omega_family (hM : M.IsZFModel) :
    SatisfiesPartialCountableACFin M ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
          ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
            ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  simpa only [satisfiesPartialCountableACFin_iff] using
    partial_countable_choice_iff_forall_disjoint_omega_family hM (P := fun a ↦ Finite ↥a)
      fun ⟨e⟩ hfin ↦ @Finite.of_equiv _ _ hfin e

/-- Indexed disjoint-family characterization of $\mathsf{AC}_{k \times \mathrm{fin}}^\omega$ in
`M`. -/
theorem satisfiesCountableACKMulFin_iff_forall_disjoint_omega_family (hM : M.IsZFModel) (k : ℕ) :
    SatisfiesCountableACKMulFin M k ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A ∧ k ∣ Nat.card ↥A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ g ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam).sUnion g ∧
          ∀ i ∈ ZFSet.omega, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  simpa only [satisfiesCountableACKMulFin_iff] using
    countable_choice_iff_forall_disjoint_omega_family hM
      (P := fun a ↦ Finite ↥a ∧ k ∣ Nat.card ↥a) fun ⟨e⟩ ⟨hfin, hdvd⟩ ↦
      ⟨@Finite.of_equiv _ _ hfin e, (Nat.card_congr e.symm).symm ▸ hdvd⟩

/-- Indexed disjoint-family characterization of $\mathsf{PAC}_{k \times \mathrm{fin}}^\omega$ in
`M`. -/
theorem satisfiesPartialCountableACKMulFin_iff_forall_disjoint_omega_family (hM : M.IsZFModel)
    (k : ℕ) :
    SatisfiesPartialCountableACKMulFin M k ↔
      ∀ U, ∀ fam ∈ M, ZFSet.IsFunc ZFSet.omega U fam →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A ∧ k ∣ Nat.card ↥A) →
        (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
          ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
            ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  simpa only [satisfiesPartialCountableACKMulFin_iff] using
    partial_countable_choice_iff_forall_disjoint_omega_family hM
      (P := fun a ↦ Finite ↥a ∧ k ∣ Nat.card ↥a) fun ⟨e⟩ ⟨hfin, hdvd⟩ ↦
      ⟨@Finite.of_equiv _ _ hfin e, (Nat.card_congr e.symm).symm ▸ hdvd⟩

/-! ### 2. Prefix-Product Equivalences: `AC_{fin}^ω ↔ PAC_{fin}^ω` and `k × fin` Variants -/

private lemma isFunc_fin_range {k : ℕ} {A B : ZFSet.{u}} (e : Fin k ≃ ↥A) (val : Fin k → ↥B) :
    ZFSet.IsFunc A B (ZFSet.range fun i : Fin k ↦ ZFSet.pair (e i).1 (val i).1) ∧
      ∀ i : Fin k, ∀ y,
        ZFSet.pair (e i).1 y ∈ (ZFSet.range fun j : Fin k ↦ ZFSet.pair (e j).1 (val j).1) ↔
          y = (val i).1 := by
  let g : Fin k → ZFSet.{u} := fun i ↦ ZFSet.pair (e i).1 (val i).1
  have hpair_iff : ∀ (i : Fin k) (y : ZFSet.{u}),
      ZFSet.pair (e i).1 y ∈ ZFSet.range g ↔ y = (val i).1 := fun i y ↦
    ⟨fun hy ↦ let ⟨j, hj⟩ := ZFSet.mem_range.mp hy; let ⟨hji, hv⟩ := ZFSet.pair_injective hj
      hv.symm.trans (congrArg (fun idx ↦ (val idx).1) (e.injective (Subtype.ext hji))),
      fun hy ↦ hy ▸ ZFSet.mem_range.mpr ⟨i, rfl⟩⟩
  refine ⟨⟨fun p hp ↦ let ⟨i, hi⟩ := ZFSet.mem_range.mp hp
      hi ▸ ZFSet.pair_mem_prod.mpr ⟨(e i).2, (val i).2⟩, fun a ha ↦ ?_⟩, hpair_iff⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩; have haEq : (e i).1 = a := congrArg Subtype.val hi
  exact ⟨(val i).1, haEq ▸ (hpair_iff i _).mpr rfl,
    fun y hy ↦ (hpair_iff i y).mp (haEq.symm ▸ hy)⟩

private lemma omega_infinite_exists_ge {J : ZFSet.{u}} (hJω : J ⊆ ZFSet.omega.{u})
    (hJInf : Infinite ↥J) (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ natZF.{u} n ∈ J := by
  by_contra! hno
  let idx : ↥J → Fin m := fun j ↦
    let hex := mem_omega_iff_natZF.mp (hJω j.2)
    ⟨Classical.choose hex, Nat.lt_of_not_ge fun hge ↦
      hno _ hge (Classical.choose_spec hex ▸ j.2)⟩
  have hinj : Function.Injective idx := fun j₁ j₂ h ↦ Subtype.ext <| by
    have h1 := Classical.choose_spec (mem_omega_iff_natZF.mp (hJω j₁.2))
    have h2 := Classical.choose_spec (mem_omega_iff_natZF.mp (hJω j₂.2))
    exact h1.trans ((congrArg natZF (congrArg Fin.val h)).trans h2.symm)
  exact hJInf.not_finite (Finite.of_injective idx hinj)

private lemma indexed_choice_of_partial_prefix (hM : M.IsZFModel) {U fam : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    {Q : ZFSet.{u} → Prop}
    (hQ : ∀ (m : ℕ) (B : ZFSet.{u}) (Afn : Fin (m + 1) → ZFSet.{u}),
      (∀ j : Fin (m + 1), ZFSet.pair (natZF j.1) (Afn j) ∈ fam) →
      Nonempty (((j : Fin (m + 1)) → ↥(Afn j)) ≃ ↥B) → Q B)
    (hpart : ∀ UB, ∀ famB ∈ M, ZFSet.IsFunc ZFSet.omega UB famB →
      (∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ famB → B ≠ ∅) →
      (∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ famB → Q B) →
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ B₁ B₂,
        ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅) →
      ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
        ∃ g ∈ M, ZFSet.IsFunc J (zfRange famB).sUnion g ∧
          ∀ i ∈ J, ∀ B s, ZFSet.pair i B ∈ famB → ZFSet.pair i s ∈ g → s ∈ B) :
    ∃ c ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam).sUnion c ∧
      ∀ i ∈ ZFSet.omega, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ c → y ∈ A := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRngM : Rng ∈ M := zfRange_mem hM hfamM
  let U' := Rng.sUnion; have hU'M : U' ∈ M := hrud.sUnion_mem hRngM
  let P := (ZFSet.omega.prod U').powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hrud.omega_mem hU'M)
  let UB := P.powerset.sep (· ∈ M); have hUBM : UB ∈ M := hM.satisfiesPowerset P hPM
  let isPre : ZFSet.{u} → ZFSet.{u} → Prop := fun n s ↦
    ZFSet.IsFunc (insert n n) U' s ∧ ∀ k ∈ insert n n, ∀ A ∈ Rng, ∀ y ∈ U',
      ZFSet.pair k A ∈ fam → ZFSet.pair k y ∈ s → y ∈ A
  have hdefPre : ZFClass.IsDef M 2 (fun xs ↦ isPre (xs 1).1 (xs 0).1) :=
    (((isDefTerm_var 1).succ hM).isFunc hM (isDefTerm_const hU'M) (isDefTerm_var 0)).and <|
      ((isDefTerm_var 1).succ hM).ball htr <| (isDefTerm_const hRngM).ball htr <|
      (isDefTerm_const hU'M).ball htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hfamM)).imp <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 3)).imp <|
          (isDefTerm_var 0).mem (isDefTerm_var 1)
  let bTerm : (Fin 1 → M) → ZFSet.{u} := fun xs ↦ P.sep (isPre (xs 0).1)
  have hdefB : IsDefTerm M 1 bTerm := (isDefTerm_const hPM).sep hM hdefPre
  obtain ⟨famB, hfamBM, hfamBFn, hfamB_iff⟩ := exists_func_of_isDefTerm hM hrud.omega_mem hUBM
    hdefB fun _ _ ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hdefB.1 _⟩
  have hBval : ∀ {n B}, n ∈ ZFSet.omega → ZFSet.pair n B ∈ famB → B = P.sep (isPre n) :=
    fun {n B} hn hB ↦ (hfamB_iff ⟨n, hrud.mem_of_mem_omega hn⟩ hn B).mp hB
  let Afn : ℕ → ZFSet.{u} := fun j ↦ Classical.choose (hfam.2 (natZF j) (natZF_mem_omega j))
  have hAfn_mem : ∀ j : ℕ, ZFSet.pair (natZF j) (Afn j) ∈ fam :=
    fun j ↦ (Classical.choose_spec (hfam.2 (natZF j) (natZF_mem_omega j))).1
  have hAfn_sub : ∀ j : ℕ, Afn j ⊆ U' := fun j _ hz ↦
    ZFSet.mem_sUnion.mpr ⟨Afn j, mem_zfRange.mpr ⟨natZF j, hAfn_mem j⟩, hz⟩
  have hEquivB : ∀ m : ℕ,
      Nonempty (((j : Fin (m + 1)) → ↥(Afn j.1)) ≃ ↥(P.sep (isPre (natZF m)))) := by
    intro m; let eDom := finEquivNatZF (m + 1)
    have hDom : insert (natZF.{u} m) (natZF m) = natZF (m + 1) := insert_natZF m
    let toB : ((j : Fin (m + 1)) → ↥(Afn j.1)) → ↥(P.sep (isPre (natZF m))) := fun f ↦
      let s := ZFSet.range fun j : Fin (m + 1) ↦ ZFSet.pair (eDom j).1 (f j).1
      ⟨s, ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun q hq ↦ by
            obtain ⟨j, rfl⟩ := ZFSet.mem_range.mp hq
            exact ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega j.1, hAfn_sub j.1 (f j).2⟩,
          hrud.range_fin_mem fun j ↦ hrud.pair_mem (hrud.natCast_toZFSet_mem j.1)
            (htr.mem_of_mem hU'M (hAfn_sub j.1 (f j).2))⟩,
        hDom ▸ (isFunc_fin_range eDom (fun j ↦ ⟨(f j).1, hAfn_sub j.1 (f j).2⟩)).1,
        fun k hk A _ y _ hkA hky ↦ by
          obtain ⟨j, hj⟩ := eDom.surjective ⟨k, hDom ▸ hk⟩
          have hjEq : (eDom j).1 = k := congrArg Subtype.val hj
          have hyEq := ((isFunc_fin_range eDom (fun i ↦ ⟨(f i).1, hAfn_sub i.1 (f i).2⟩)).2 j
            y).mp (hjEq.symm ▸ hky)
          have hAEq := (hfam.2 (natZF j.1) (natZF_mem_omega j.1)).unique
            (hjEq ▸ hkA : ZFSet.pair (eDom j).1 A ∈ fam) (hAfn_mem j.1)
          exact hAEq ▸ hyEq ▸ (f j).2⟩⟩
    refine ⟨Equiv.ofBijective toB ⟨fun f₁ f₂ h ↦ funext fun j ↦ Subtype.ext ?_, fun ⟨s, hs⟩ ↦ ?_⟩⟩
    · have hsEq : (toB f₁).1 = (toB f₂).1 := congrArg Subtype.val h
      have hm1 : ZFSet.pair (eDom j).1 (f₁ j).1 ∈ (toB f₂).1 :=
        hsEq ▸ ZFSet.mem_range.mpr ⟨j, rfl⟩
      exact ((isFunc_fin_range eDom (fun i ↦ ⟨(f₂ i).1, hAfn_sub i.1 (f₂ i).2⟩)).2 j _).mp hm1
    · obtain ⟨_, hfn, hmem⟩ := ZFSet.mem_sep.mp hs
      have hdom_mem : ∀ j : Fin (m + 1), (eDom j).1 ∈ insert (natZF m) (natZF m) := fun j ↦ by
        rw [hDom]; exact (eDom j).2
      let f : (j : Fin (m + 1)) → ↥(Afn j.1) := fun j ↦
        let y := zfFuncToMap hfn ⟨(eDom j).1, hdom_mem j⟩
        ⟨y.1, hmem _ (hdom_mem j) (Afn j.1) (mem_zfRange.mpr ⟨natZF j.1, hAfn_mem j.1⟩) y.1 y.2
          (hAfn_mem j.1) (pair_zfFuncToMap_mem hfn ⟨(eDom j).1, hdom_mem j⟩)⟩
      refine ⟨f, Subtype.ext (ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)⟩
      · obtain ⟨j, rfl⟩ := ZFSet.mem_range.mp hp
        exact pair_zfFuncToMap_mem hfn ⟨(eDom j).1, hdom_mem j⟩
      · obtain ⟨k, hk, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfn.1 hp)
        obtain ⟨j, hj⟩ := eDom.surjective ⟨k, by rw [← hDom]; exact hk⟩
        have hkEq : (eDom j).1 = k := congrArg Subtype.val hj
        have hyEq : (f j).1 = y := congrArg Subtype.val
          ((zfFuncToMap_eq_iff hfn ⟨(eDom j).1, hdom_mem j⟩ ⟨y, hy⟩).mpr (by rw [hkEq]; exact hp))
        exact ZFSet.mem_range.mpr ⟨j, by simp only [hkEq, hyEq]⟩
  obtain ⟨J, hJM, hJω, hJInf, g, hgM, hg, hgmem⟩ := hpart UB famB hfamBM hfamBFn
    (fun i hi B hiB h0 ↦ by
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hi
      obtain ⟨⟨e⟩⟩ := hEquivB m
      have hnePi : Nonempty ((j : Fin (m + 1)) → ↥(Afn j.1)) := ⟨fun j ↦
        let hex := (ZFSet.eq_empty_or_nonempty (Afn j.1)).resolve_left
          (hne (natZF j.1) (natZF_mem_omega j.1) _ (hAfn_mem j.1))
        ⟨Classical.choose hex, Classical.choose_spec hex⟩⟩
      let ⟨s, hs⟩ := e (Classical.arbitrary _)
      exact ZFSet.notMem_empty s (h0 ▸ hBval hi hiB ▸ hs))
    (fun i hi B hiB ↦ by
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hi
      exact hBval hi hiB ▸ hQ m _ (fun j ↦ Afn j.1) (fun j ↦ hAfn_mem j.1) (hEquivB m))
    (fun i hi j hj hij B₁ B₂ hiB₁ hjB₂ ↦ by
      ext s; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hs₁, hs₂⟩
      rw [hBval hi hiB₁] at hs₁; rw [hBval hj hjB₂] at hs₂
      have hIns : insert i i = insert j j :=
        dom_eq_of_isFunc_eq (ZFSet.mem_sep.mp hs₁).2.1 (ZFSet.mem_sep.mp hs₂).2.1
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hi; obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hj
      exact hij (ZFClass.insert_self_inj_of_isOrdinal
        (ZFSet.isOrdinal_toZFSet m) (ZFSet.isOrdinal_toZFSet n) hIns))
  let UB' := (zfRange famB).sUnion
  have hUB'M : UB' ∈ M := hrud.sUnion_mem (zfRange_mem hM hfamBM)
  let Rc : ZFSet.{u} → ZFSet.{u} → Prop := fun m y ↦
    ∃ n ∈ J, ∃ s ∈ UB', ZFSet.pair n s ∈ g ∧ m ∈ insert n n ∧ ZFSet.pair m y ∈ s ∧
      ∀ n' ∈ J, n' ∈ n → m ∉ insert n' n'
  let c := (ZFSet.omega.prod U').sep
    (fun p ↦ ∃ m ∈ ZFSet.omega, ∃ y ∈ U', p = ZFSet.pair m y ∧ Rc m y)
  have hcM : c ∈ M := sep_graph_mem hM hrud.omega_mem hU'M (R := Rc) <|
    (isDefTerm_const hJM).bex htr <| (isDefTerm_const hUB'M).bex htr <|
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hgM)).and <|
      ((isDefTerm_var 3).mem ((isDefTerm_var 1).succ hM)).and <|
      (((isDefTerm_var 3).pair hM (isDefTerm_var 2)).mem (isDefTerm_var 0)).and <|
      (isDefTerm_const hJM).ball htr <|
        ((isDefTerm_var 0).mem (isDefTerm_var 2)).imp
          ((isDefTerm_var 4).mem ((isDefTerm_var 0).succ hM)).not
  refine ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun m hm ↦ ?_⟩, fun m hm A y hmA hmy ↦ ?_⟩
  · obtain ⟨m₀, rfl⟩ := mem_omega_iff_natZF.mp hm
    classical
    have hex : ∃ n : ℕ, m₀ ≤ n ∧ natZF.{u} n ∈ J := omega_infinite_exists_ge hJω hJInf m₀
    let n₀ := Nat.find hex
    have hn₀ : m₀ ≤ n₀ ∧ natZF.{u} n₀ ∈ J := Nat.find_spec hex
    obtain ⟨B₀, hB₀mem, _⟩ := hfamBFn.2 (natZF n₀) (natZF_mem_omega n₀)
    obtain ⟨s₀, hgs₀, _⟩ := hg.2 (natZF n₀) hn₀.2
    have hs₀B : s₀ ∈ P.sep (isPre (natZF n₀)) :=
      hBval (natZF_mem_omega n₀) hB₀mem ▸ hgmem _ hn₀.2 B₀ s₀ hB₀mem hgs₀
    have hs₀U' : s₀ ∈ UB' := ZFSet.mem_sUnion.mpr
      ⟨B₀, mem_zfRange.mpr ⟨natZF n₀, hB₀mem⟩, hgmem _ hn₀.2 B₀ s₀ hB₀mem hgs₀⟩
    have hm₀s : natZF m₀ ∈ insert (natZF n₀) (natZF n₀) := mem_insert_natZF_iff.mpr hn₀.1
    obtain ⟨y₀, hs₀y₀, _⟩ := (ZFSet.mem_sep.mp hs₀B).2.1.2 (natZF m₀) hm₀s
    have hy₀U' : y₀ ∈ U' := (ZFSet.pair_mem_prod.mp ((ZFSet.mem_sep.mp hs₀B).2.1.1 hs₀y₀)).2
    have hmin₀ : ∀ n' ∈ J, n' ∈ natZF.{u} n₀ → natZF.{u} m₀ ∉ insert n' n' := by
      intro n' hn'J hn'lt hm'
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp (hJω hn'J)
      exact Nat.find_min hex (mem_natZF_iff.mp hn'lt) ⟨mem_insert_natZF_iff.mp hm', hn'J⟩
    refine ⟨y₀, (mem_sep_pair_iff (R := Rc) hm hy₀U').mpr
        ⟨natZF n₀, hn₀.2, s₀, hs₀U', hgs₀, hm₀s, hs₀y₀, hmin₀⟩, fun y' hy' ↦ ?_⟩
    obtain ⟨n, hnJ, s, _, hns, hmIns, hmy', hmin⟩ := (mem_sep_pair_iff (R := Rc) hm
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hy').1).2).mp hy'
    obtain ⟨n₁, rfl⟩ := mem_omega_iff_natZF.mp (hJω hnJ)
    have hnEq : n₁ = n₀ := by
      rcases lt_trichotomy n₁ n₀ with hlt | rfl | hgt
      · exact (Nat.find_min hex hlt ⟨mem_insert_natZF_iff.mp hmIns, hnJ⟩).elim
      · rfl
      · exact (hmin (natZF n₀) hn₀.2 (mem_natZF_iff.mpr hgt) hm₀s).elim
    subst hnEq
    have hsEq : s = s₀ := (hg.2 (natZF n₀) hn₀.2).unique hns hgs₀
    exact ((ZFSet.mem_sep.mp hs₀B).2.1.2 (natZF m₀) hm₀s).unique (hsEq ▸ hmy') hs₀y₀
  · obtain ⟨n, hnJ, s, _, hns, hmIns, hmy', _⟩ := (mem_sep_pair_iff (R := Rc) hm
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hmy).1).2).mp hmy
    obtain ⟨B, hBmem, _⟩ := hfamBFn.2 n (hJω hnJ)
    have hsB : s ∈ P.sep (isPre n) := hBval (hJω hnJ) hBmem ▸ hgmem n hnJ B s hBmem hns
    exact (ZFSet.mem_sep.mp hsB).2.2 m hmIns A (mem_zfRange.mpr ⟨m, hmA⟩) y
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hmy).1).2 hmA hmy'

/-- Equivalence between countable choice for finite sets and its partial form. -/
theorem satisfiesCountableACFin_iff_satisfiesPartialCountableACFin (hM : M.IsZFModel) :
    SatisfiesCountableACFin M ↔ SatisfiesPartialCountableACFin M := by
  refine ⟨fun hAC ↦ satisfiesPartialCountableACFin_iff.mpr fun x hxM heqv h0x hfin ↦
      hasPartialChoiceFunc_iff.mpr ⟨x, hxM, fun _ hz ↦ hz, infinite_of_equipotent_omega heqv,
        satisfiesCountableACFin_iff.mp hAC x hxM heqv h0x hfin⟩, fun hPAC ↦ ?_⟩
  rw [satisfiesCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin _
  exact indexed_choice_of_partial_prefix hM hfamM hfam hne
    (Q := fun B ↦ Finite ↥B) (fun m B Afn hmem ⟨e⟩ ↦ by
      have _ : ∀ j : Fin (m + 1), Finite ↥(Afn j) :=
        fun j ↦ hfin (natZF j.1) (natZF_mem_omega j.1) _ (hmem j)
      exact Finite.of_equiv _ e)
    ((satisfiesPartialCountableACFin_iff_forall_disjoint_omega_family hM).mp hPAC)

/-- Equivalence between partial and full countable choice for finite sets of sizes divisible by
$k$. -/
theorem satisfiesPartialCountableACKMulFin_iff_satisfiesCountableACKMulFin (hM : M.IsZFModel)
    (k : ℕ) :
    SatisfiesPartialCountableACKMulFin M k ↔ SatisfiesCountableACKMulFin M k := by
  refine ⟨fun hPAC ↦ ?_, fun hAC ↦ satisfiesPartialCountableACKMulFin_iff.mpr
      fun x hxM heqv h0x hfin ↦ hasPartialChoiceFunc_iff.mpr
        ⟨x, hxM, fun _ hz ↦ hz, infinite_of_equipotent_omega heqv,
          satisfiesCountableACKMulFin_iff.mp hAC x hxM heqv h0x hfin⟩⟩
  rw [satisfiesCountableACKMulFin_iff_forall_disjoint_omega_family hM k]
  intro U fam hfamM hfam hne hfin _
  exact indexed_choice_of_partial_prefix hM hfamM hfam hne
    (Q := fun B ↦ Finite ↥B ∧ k ∣ Nat.card ↥B)
    (fun m B Afn hmem ⟨e⟩ ↦ by
      have h0 := hfin (natZF 0) (natZF_mem_omega 0) _ (hmem 0)
      have _ : ∀ j : Fin (m + 1), Finite ↥(Afn j) :=
        fun j ↦ (hfin (natZF j.1) (natZF_mem_omega j.1) _ (hmem j)).1
      refine ⟨Finite.of_equiv _ e, ?_⟩
      rw [Nat.card_congr e.symm, Nat.card_pi]
      exact dvd_trans h0.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)))
    ((satisfiesPartialCountableACKMulFin_iff_forall_disjoint_omega_family hM k).mp hPAC)

/-- Equivalence between $\mathsf{AC}_{k \times \mathrm{fin}}^\omega$ and
$\mathsf{AC}_{\mathrm{fin}}^\omega$ for every $k \ge 2$. -/
theorem satisfiesCountableACKMulFin_iff_satisfiesCountableACFin (hM : M.IsZFModel) {k : ℕ}
    (hk : 2 ≤ k) : SatisfiesCountableACKMulFin M k ↔ SatisfiesCountableACFin M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ⟨fun hACk ↦ ?_, fun hAC ↦ satisfiesCountableACKMulFin_iff.mpr
    fun x hxM heqv h0x hall ↦ satisfiesCountableACFin_iff.mp hAC x hxM heqv h0x
      fun a ha ↦ (hall a ha).1⟩
  rw [satisfiesCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin hdisj
  let kZF := natZF.{u} k
  have hkM : kZF ∈ M := hrud.natCast_toZFSet_mem k
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  let Rng := zfRange fam; have hRngM : Rng ∈ M := zfRange_mem hM hfamM
  let U' := Rng.sUnion; have hU'M : U' ∈ M := hrud.sUnion_mem hRngM
  let P := (U'.prod kZF).powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hU'M hkM)
  let prodTerm : (Fin 1 → M) → ZFSet.{u} := fun xs ↦
    (U'.prod kZF).sep (fun q ↦ ∃ A ∈ Rng, ZFSet.pair (xs 0).1 A ∈ fam ∧
      ∃ a ∈ A, ∃ b ∈ kZF, q = ZFSet.pair a b)
  have hdefProd : IsDefTerm M 1 prodTerm := (isDefTerm_const (hrud.prod_mem hU'M hkM)).sep hM <|
    (isDefTerm_const hRngM).bex htr <|
      (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
      (isDefTerm_var 0).bex htr <| (isDefTerm_const hkM).bex htr <|
        (isDefTerm_var 3).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))
  obtain ⟨famD, hfamDM, hfamDFn, hfamD_iff⟩ := exists_func_of_isDefTerm hM hrud.omega_mem hPM
    hdefProd fun _ _ ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hdefProd.1 _⟩
  have hDval : ∀ {i A D}, i ∈ ZFSet.omega → ZFSet.pair i A ∈ fam → ZFSet.pair i D ∈ famD →
      D = A.prod kZF := fun {i A D} hi hiA hiD ↦ by
    rw [(hfamD_iff ⟨i, hrud.mem_of_mem_omega hi⟩ hi D).mp hiD]
    ext q; simp only [prodTerm, Matrix.cons_val_zero, ZFSet.mem_sep, ZFSet.mem_prod]
    refine ⟨fun ⟨_, A', _, hiA', hq⟩ ↦ ((hfam.2 i hi).unique hiA' hiA) ▸ hq,
      fun ⟨a, ha, b, hb, hq⟩ ↦
        ⟨⟨a, ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, ha⟩, b, hb, hq⟩,
          A, mem_zfRange.mpr ⟨i, hiA⟩, hiA, a, ha, b, hb, hq⟩⟩
  obtain ⟨gD, hgDM, hgD, hgDmem⟩ :=
    (satisfiesCountableACKMulFin_iff_forall_disjoint_omega_family hM k).mp hACk
      P famD hfamDM hfamDFn
      (fun i hi D hiD h0 ↦ by
        obtain ⟨A, hiA, _⟩ := hfam.2 i hi
        obtain ⟨a, ha⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne i hi A hiA)
        exact ZFSet.notMem_empty (ZFSet.pair a (natZF 0))
          (h0 ▸ hDval hi hiA hiD ▸ ZFSet.pair_mem_prod.mpr ⟨ha, mem_natZF_iff.mpr hkpos⟩))
      (fun i hi D hiD ↦ by
        obtain ⟨A, hiA, _⟩ := hfam.2 i hi
        rw [hDval hi hiA hiD]
        let eqv : ↥(A.prod kZF) ≃ ↥A × Fin k :=
          equivProd.trans (Equiv.prodCongr (Equiv.refl ↥A) (finEquivNatZF k).symm)
        have _ : Finite ↥A := hfin i hi A hiA
        refine ⟨Finite.of_equiv _ eqv.symm, ?_⟩
        rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_fin]; exact dvd_mul_left k _)
      (fun i hi j hj hij D₁ D₂ hiD₁ hjD₂ ↦ by
        obtain ⟨A₁, hiA₁, _⟩ := hfam.2 i hi; obtain ⟨A₂, hjA₂, _⟩ := hfam.2 j hj
        rw [hDval hi hiA₁ hiD₁, hDval hj hjA₂ hjD₂]
        ext q; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨h₁, h₂⟩
        obtain ⟨a₁, ha₁, _, _, rfl⟩ := ZFSet.mem_prod.mp h₁
        obtain ⟨a₂, ha₂, _, _, hp⟩ := ZFSet.mem_prod.mp h₂
        have hA0 := hdisj i hi j hj hij A₁ A₂ hiA₁ hjA₂
        exact ZFSet.notMem_empty a₁ (hA0 ▸ ZFSet.mem_inter.mpr
          ⟨ha₁, (ZFSet.pair_injective hp).1 ▸ ha₂⟩))
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop := fun i a ↦ ∃ b ∈ kZF, ZFSet.pair i (ZFSet.pair a b) ∈ gD
  let g := (ZFSet.omega.prod U').sep
    (fun p ↦ ∃ i ∈ ZFSet.omega, ∃ a ∈ U', p = ZFSet.pair i a ∧ Rg i a)
  have hgM : g ∈ M := sep_graph_mem hM hrud.omega_mem hU'M (R := Rg) <|
    (isDefTerm_const hkM).bex htr <|
      ((isDefTerm_var 2).pair hM ((isDefTerm_var 1).pair hM (isDefTerm_var 0))).mem
        (isDefTerm_const hgDM)
  refine ⟨g, hgM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun i hi ↦ ?_⟩, fun i hi A a hiA hia ↦ ?_⟩
  · obtain ⟨D, hiD, _⟩ := hfamDFn.2 i hi
    obtain ⟨A, hiA, _⟩ := hfam.2 i hi
    obtain ⟨q, hiq, _⟩ := hgD.2 i hi
    have hqprod := hgDmem i hi D q hiD hiq
    rw [hDval hi hiA hiD] at hqprod
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hqprod
    have haU' : a ∈ U' := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, ha⟩
    refine ⟨a, (mem_sep_pair_iff (R := Rg) hi haU').mpr ⟨b, hb, hiq⟩, fun a' ha' ↦ ?_⟩
    obtain ⟨b', _, hiq'⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp ha').1).2).mp ha'
    exact (ZFSet.pair_injective ((hgD.2 i hi).unique hiq' hiq)).1
  · obtain ⟨b, _, hiab⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hia).1).2).mp hia
    obtain ⟨D, hiD, _⟩ := hfamDFn.2 i hi
    exact (ZFSet.pair_mem_prod.mp (hDval hi hiA hiD ▸ hgDmem i hi D _ hiD hiab)).1

/-- Equivalence between $\mathsf{PAC}_{k \times \mathrm{fin}}^\omega$ and
$\mathsf{AC}_{\mathrm{fin}}^\omega$ for every $k \ge 2$. -/
theorem satisfiesPartialCountableACKMulFin_iff_satisfiesCountableACFin (hM : M.IsZFModel) {k : ℕ}
    (hk : 2 ≤ k) : SatisfiesPartialCountableACKMulFin M k ↔ SatisfiesCountableACFin M :=
  (satisfiesPartialCountableACKMulFin_iff_satisfiesCountableACKMulFin hM k).trans
    (satisfiesCountableACKMulFin_iff_satisfiesCountableACFin hM hk)

/-! ### 4. Countable Union of Finite Sets Equivalence -/

/-- Countable union of finite sets principle in `M`: whenever $x \in M$ satisfies
$x \preceq \omega$ and every $a \in x$ is finite, $\bigcup x \preceq \omega$ in `M`. -/
def SatisfiesCountableUnionFinite (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, CardLE M x ZFSet.omega.{u} → (∀ a ∈ x, Finite ↥a) →
    CardLE M (ZFSet.sUnion x) ZFSet.omega.{u}

theorem satisfiesCountableUnionFinite_def (M : ZFClass.{u}) : SatisfiesCountableUnionFinite M =
    (∀ x ∈ M, CardLE M x ZFSet.omega.{u} → (∀ a ∈ x, Finite ↥a) →
      CardLE M (ZFSet.sUnion x) ZFSet.omega.{u}) := by rfl

@[grind =] theorem satisfiesCountableUnionFinite_iff : SatisfiesCountableUnionFinite M ↔
    ∀ x ∈ M, CardLE M x ZFSet.omega.{u} → (∀ a ∈ x, Finite ↥a) →
      CardLE M (ZFSet.sUnion x) ZFSet.omega.{u} := by rfl

private lemma isZFWellOrderable_of_cardLE_local (hM : M.IsZFModel) {X Y : ZFSet.{u}}
    (hXM : X ∈ M) (hYM : Y ∈ M) (hle : CardLE M X Y) (hwo : IsZFWellOrderable M Y) :
    IsZFWellOrderable M X := by
  let htr := hM.isTransitiveClass
  obtain ⟨j, hjM, hj⟩ := cardLE_iff.mp hle
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq
  let winv := ZFClass.zfInv Y ξ.toZFSet w
  have hwinvM : winv ∈ M := hM.zfInv_mem hξM hYM hwM
  have hwinv := ZFClass.zfInv_isZFBijection hw
  let g := ZFClass.zfComp X ξ.toZFSet j winv
  have hgM : g ∈ M := hM.zfComp_mem hXM hYM hξM hjM hwinvM hj.1.1
  have hg : ZFSet.IsZFInjection X ξ.toZFSet g :=
    ZFClass.zfComp_isZFInjection hj hwinv.isZFInjection
  let Rrel : ZFSet.{u} → ZFSet.{u} → Prop := fun a b ↦
    ∃ α ∈ ξ.toZFSet, ∃ β ∈ ξ.toZFSet, ZFSet.pair a α ∈ g ∧ ZFSet.pair b β ∈ g ∧ α ∈ β
  let R := (X.prod X).sep (fun p ↦ ∃ a ∈ X, ∃ b ∈ X, p = ZFSet.pair a b ∧ Rrel a b)
  have hRM : R ∈ M := sep_graph_mem hM hXM hXM (R := Rrel) <|
    (isDefTerm_const hξM).bex htr <| (isDefTerm_const hξM).bex htr <|
      (((isDefTerm_var 3).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hgM)).and <|
      (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hgM)).and
        (ZFClass.IsDef.of_mem 1 0)
  let gm : ↥X → ↥(ξ.toZFSet) := zfFuncToMap hg.1
  have hgminj : Function.Injective gm := fun x₁ x₂ h ↦ Subtype.ext
    (hg.2 x₁.1 x₁.2 x₂.1 x₂.2 (gm x₁).1 (pair_zfFuncToMap_mem hg.1 x₁)
      (by rw [h]; exact pair_zfFuncToMap_mem hg.1 x₂))
  have hRiff : (fun a b : ↥X ↦ ZFSet.pair a.1 b.1 ∈ R) =
      Function.onFun (Subrel (· ∈ ·) (· ∈ ξ.toZFSet)) gm := by
    ext a b; refine (mem_sep_pair_iff (R := Rrel) a.2 b.2).trans
      ⟨fun ⟨α, _, β, _, haα, hbβ, hαβ⟩ ↦ ?_, fun h ↦ ⟨(gm a).1, (gm a).2, (gm b).1, (gm b).2,
        pair_zfFuncToMap_mem hg.1 a, pair_zfFuncToMap_mem hg.1 b, h⟩⟩
    have hα := (hg.1.2 a.1 a.2).unique (pair_zfFuncToMap_mem hg.1 a) haα
    have hβ := (hg.1.2 b.1 b.2).unique (pair_zfFuncToMap_mem hg.1 b) hbβ
    change (gm a).1 ∈ (gm b).1; rw [hα, hβ]; exact hαβ
  have : IsWellOrder ↥(ξ.toZFSet) (Subrel (· ∈ ·) (· ∈ ξ.toZFSet)) :=
    (ZFSet.isOrdinal_toZFSet ξ).isWellOrder
  exact (isZFWellOrderable_iff_exists_wellOrder hM hXM).mpr ⟨R, hRM, hRiff ▸ hgminj.isWellOrder _⟩

private lemma isZFWellOrderable_omega (hM : M.IsZFModel) : IsZFWellOrderable M ZFSet.omega.{u} :=
  isZFWellOrderable_iff.mpr ⟨Ordinal.omega0, hM.omega0_toZFSet_mem,
    ZFSet.omega_eq_toZFSet_omega0 ▸ Equipotent.refl hM hM.isRudimentaryClosed.omega_mem⟩

private lemma equipotent_omega_of_cardLE_omega_of_infinite (hM : M.IsZFModel) (hxM : x ∈ M)
    (hle : CardLE M x ZFSet.omega.{u}) (hinf : Infinite ↥x) : Equipotent M ZFSet.omega.{u} x := by
  let htr := hM.isTransitiveClass
  obtain ⟨f, hfM, hf⟩ := cardLE_iff.mp hle
  let S := zfRange f; have hSM : S ∈ M := zfRange_mem hM hfM
  have hSsub : S ⊆ ZFSet.omega := zfRange_subset_of_isFunc hf.1
  have hfbij : ZFSet.IsZFBijection x S f :=
    ⟨isFunc_zfRange_of_isFunc hf.1, hf.2, fun b hb ↦
      let ⟨a, hab⟩ := mem_zfRange.mp hb; ⟨a, (ZFSet.pair_mem_prod.mp (hf.1.1 hab)).1, hab⟩⟩
  have hSinf : Infinite ↥S := by
    have _ : Infinite ↥x := hinf
    exact Infinite.of_injective _ (equivOfIsZFBijection hfbij).injective
  let R := (S.prod S).sep (fun p ↦ ∃ a ∈ S, ∃ b ∈ S, p = ZFSet.pair a b ∧ a ∈ b)
  have hRM : R ∈ M := sep_graph_mem hM hSM hSM (R := fun a b ↦ a ∈ b) (ZFClass.IsDef.of_mem 1 0)
  let emb : ↥S → ↥(Ordinal.omega0.toZFSet) := fun a ↦
    ⟨a.1, by rw [← ZFSet.omega_eq_toZFSet_omega0]; exact hSsub a.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ↥(Ordinal.omega0.toZFSet) → ZFSet.{u}) h)
  have hRrel : (fun a b : ↥S ↦ ZFSet.pair a.1 b.1 ∈ R) =
      Function.onFun (Subrel (· ∈ ·) (· ∈ Ordinal.omega0.toZFSet)) emb := by
    ext a b; exact mem_sep_pair_iff (R := fun u v ↦ u ∈ v) a.2 b.2
  have : IsWellOrder ↥(Ordinal.omega0.toZFSet) (Subrel (· ∈ ·) (· ∈ Ordinal.omega0.toZFSet)) :=
    (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isWellOrder
  have hwo : IsWellOrder ↥S (fun a b ↦ ZFSet.pair a.1 b.1 ∈ R) := hRrel ▸ hemb.isWellOrder _
  obtain ⟨ξ, hξM, g, hgM, hrel⟩ := hM.exists_ord_relIso hSM hRM hwo
  have hξEq : ξ = Ordinal.omega0 := by
    rcases lt_trichotomy ξ Ordinal.omega0 with hlt | rfl | hgt
    · obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hlt
      have _ : Finite ↥(ξ.toZFSet) := hm ▸ Finite.of_equiv _ (finEquivNatZF m)
      exact False.elim
        (hSinf.not_finite (Finite.of_equiv _ (equivOfIsZFBijection hrel.isZFBijection)))
    · rfl
    · have hωξ : Ordinal.omega0.toZFSet ∈ ξ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      obtain ⟨s₀, hωs₀, _⟩ := hrel.isZFBijection.1.2 _ hωξ
      have hs₀S := (ZFSet.pair_mem_prod.mp (hrel.isZFBijection.1.1 hωs₀)).2
      obtain ⟨m, hm⟩ := mem_omega_iff_natZF.mp (hSsub hs₀S)
      let toM : ℕ → ↥(natZF.{u} m) := fun i ↦
        let hi : natZF.{u} i ∈ ξ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans (Ordinal.lt_omega0.mpr ⟨i, rfl⟩) hgt)
        let gi := zfFuncToMap hrel.isZFBijection.1 ⟨natZF i, hi⟩
        have hlt_ord : ZFSet.pair gi.1 s₀ ∈ R := (ZFSet.isZFOrdRelIso_iff.mp hrel).2.2.2
          (natZF i) hi Ordinal.omega0.toZFSet hωξ gi.1 gi.2 s₀ hs₀S
          (pair_zfFuncToMap_mem hrel.isZFBijection.1 ⟨natZF i, hi⟩) hωs₀ |>.mp
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_omega0.mpr ⟨i, rfl⟩))
        ⟨gi.1, hm ▸ (mem_sep_pair_iff (R := fun u v ↦ u ∈ v) gi.2 hs₀S).mp hlt_ord⟩
      have hinj : Function.Injective toM := fun i₁ i₂ h ↦ by
        have h1 : natZF.{u} i₁ ∈ ξ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans (Ordinal.lt_omega0.mpr ⟨i₁, rfl⟩) hgt)
        have h2 : natZF.{u} i₂ ∈ ξ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans (Ordinal.lt_omega0.mpr ⟨i₂, rfl⟩) hgt)
        exact natZF_injective (hrel.isZFBijection.2.1 _ h1 _ h2 (toM i₁).1
          (pair_zfFuncToMap_mem hrel.isZFBijection.1 ⟨natZF i₁, h1⟩)
          ((congrArg Subtype.val h).symm ▸
            pair_zfFuncToMap_mem hrel.isZFBijection.1 ⟨natZF i₂, h2⟩))
      have _ : Finite ↥(natZF.{u} m) := Finite.of_equiv _ (finEquivNatZF m)
      exact False.elim (@not_finite ℕ inferInstance (Finite.of_injective toM hinj))
  have hgBij : ZFSet.IsZFBijection ZFSet.omega S g :=
    ZFSet.omega_eq_toZFSet_omega0 ▸ hξEq ▸ hrel.isZFBijection
  exact (equipotent_iff.mpr ⟨g, hgM, hgBij⟩).trans hM hM.isRudimentaryClosed.omega_mem hSM hxM
    ((equipotent_iff.mpr ⟨f, hfM, hfbij⟩).symm hM hxM hSM)

private lemma eq_natZF_iff {m n : ℕ} : natZF.{u} m = natZF.{u} n ↔ m = n :=
  natZF_injective.eq_iff

private lemma mem_omega_of_mem_mem_omega {m k : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hk : k ∈ m) : k ∈ ZFSet.omega.{u} := by
  obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hm
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  rw [ZFSet.omega_eq_toZFSet_omega0]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))

private lemma nat_pair_lt_iff (a₁ b₁ a₂ b₂ : ℕ) :
    Nat.pair a₁ b₁ < Nat.pair a₂ b₂ ↔
      (a₁ < b₁ ∧ a₂ < b₂ ∧ (b₁ < b₂ ∨ (b₁ = b₂ ∧ a₁ < a₂))) ∨
      (a₁ < b₁ ∧ ¬ a₂ < b₂ ∧ (b₁ < a₂ ∨ b₁ = a₂)) ∨
      (¬ a₁ < b₁ ∧ a₂ < b₂ ∧ a₁ < b₂) ∨
      (¬ a₁ < b₁ ∧ ¬ a₂ < b₂ ∧ (a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂))) := by
  have hsq : ∀ {x y : ℕ}, x ≤ y → x * x ≤ y * y := fun h ↦ Nat.mul_le_mul h h
  have hsqlt : ∀ {x y : ℕ}, x < y → x * x + x + x + 1 ≤ y * y := fun h ↦ by
    have h1 := Nat.mul_le_mul h h; rw [Nat.succ_mul, Nat.mul_succ] at h1; omega
  by_cases h₁ : a₁ < b₁ <;> by_cases h₂ : a₂ < b₂
  · simp only [Nat.pair, h₁, h₂, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have := hsqlt hlt; exact iff_of_true (by omega) (Or.inl hlt)
    · exact ⟨fun h ↦ Or.inr ⟨rfl, by omega⟩, fun h ↦ by rcases h with hlt | ⟨_, _⟩ <;> omega⟩
    · have := hsqlt hgt; exact iff_of_false (by omega) (by rintro (hlt | ⟨_, _⟩) <;> omega)
  · simp only [Nat.pair, h₁, h₂, ↓reduceIte, not_false_eq_true, not_true_eq_false,
      false_and, true_and, or_false, false_or]
    rcases le_or_gt b₁ a₂ with hle | hgt
    · have := hsq hle; exact iff_of_true (by omega) (lt_or_eq_of_le hle)
    · have := hsqlt hgt; exact iff_of_false (by omega) (by rintro (hlt | rfl) <;> omega)
  · simp only [Nat.pair, h₁, h₂, ↓reduceIte, not_false_eq_true, not_true_eq_false,
      false_and, true_and, or_false, false_or]
    rcases lt_or_ge a₁ b₂ with hlt | hge
    · have := hsqlt hlt; exact iff_of_true (by omega) hlt
    · have := hsq hge; exact iff_of_false (by omega) (by omega)
  · simp only [Nat.pair, h₁, h₂, ↓reduceIte, not_false_eq_true, false_and, true_and, false_or]
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have := hsqlt hlt; exact iff_of_true (by omega) (Or.inl hlt)
    · exact ⟨fun h ↦ Or.inr ⟨rfl, by omega⟩, fun h ↦ by rcases h with hlt | ⟨_, _⟩ <;> omega⟩
    · have := hsqlt hgt; exact iff_of_false (by omega) (by rintro (hlt | ⟨_, _⟩) <;> omega)

private lemma omega_prod_omega_equipotent_omega (hM : M.IsZFModel) :
    Equipotent M (ZFSet.omega.{u}.prod ZFSet.omega.{u}) ZFSet.omega.{u} := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let W := ZFSet.omega.{u}.prod ZFSet.omega.{u}
  have hWM : W ∈ M := hrud.prod_mem hrud.omega_mem hrud.omega_mem
  let pairLtZF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u₁ v₁ u₂ v₂ ↦
    (u₁ ∈ v₁ ∧ u₂ ∈ v₂ ∧ (v₁ ∈ v₂ ∨ (v₁ = v₂ ∧ u₁ ∈ u₂))) ∨
    (u₁ ∈ v₁ ∧ ¬ u₂ ∈ v₂ ∧ (v₁ ∈ u₂ ∨ v₁ = u₂)) ∨
    (¬ u₁ ∈ v₁ ∧ u₂ ∈ v₂ ∧ u₁ ∈ v₂) ∨
    (¬ u₁ ∈ v₁ ∧ ¬ u₂ ∈ v₂ ∧ (u₁ ∈ u₂ ∨ (u₁ = u₂ ∧ v₁ ∈ v₂)))
  have hdefLT : ZFClass.IsDef M 4 (fun xs ↦ pairLtZF (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
    ((ZFClass.IsDef.of_mem 0 1).and ((ZFClass.IsDef.of_mem 2 3).and
      ((ZFClass.IsDef.of_mem 1 3).or
        ((ZFClass.IsDef.of_eq 1 3).and (ZFClass.IsDef.of_mem 0 2))))).or <|
    ((ZFClass.IsDef.of_mem 0 1).and ((ZFClass.IsDef.of_mem 2 3).not.and
      ((ZFClass.IsDef.of_mem 1 2).or (ZFClass.IsDef.of_eq 1 2)))).or <|
    ((ZFClass.IsDef.of_mem 0 1).not.and ((ZFClass.IsDef.of_mem 2 3).and
      (ZFClass.IsDef.of_mem 0 3))).or <|
    ((ZFClass.IsDef.of_mem 0 1).not.and ((ZFClass.IsDef.of_mem 2 3).not.and
      ((ZFClass.IsDef.of_mem 0 2).or
        ((ZFClass.IsDef.of_eq 0 2).and (ZFClass.IsDef.of_mem 1 3)))))
  let R := (W.prod W).sep (fun p ↦ ∃ u₁ ∈ ZFSet.omega, ∃ v₁ ∈ ZFSet.omega,
    ∃ u₂ ∈ ZFSet.omega, ∃ v₂ ∈ ZFSet.omega,
    p = ZFSet.pair (ZFSet.pair u₁ v₁) (ZFSet.pair u₂ v₂) ∧ pairLtZF u₁ v₁ u₂ v₂)
  have hRM : R ∈ M := sep_mem_of_isDef hM (hrud.prod_mem hWM hWM) <|
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hrud.omega_mem).bex htr <|
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hrud.omega_mem).bex htr <|
      ((isDefTerm_var 4).eq (((isDefTerm_var 3).pair hM (isDefTerm_var 2)).pair hM
        ((isDefTerm_var 1).pair hM (isDefTerm_var 0)))).and (hdefLT.relabel ![3, 2, 1, 0])
  let natEquivOmega : ℕ ≃ ↥ZFSet.omega.{u} := Equiv.ofBijective
    (fun n ↦ ⟨natZF n, natZF_mem_omega n⟩)
    ⟨fun _ _ h ↦ natZF_injective (congrArg Subtype.val h),
      fun ⟨_, hz⟩ ↦ let ⟨n, hn⟩ := mem_omega_iff_natZF.mp hz; ⟨n, Subtype.ext hn.symm⟩⟩
  let e : ℕ ≃ ↥W :=
    Nat.pairEquiv.symm.trans ((natEquivOmega.prodCongr natEquivOmega).trans equivProd.symm)
  have he_val : ∀ n : ℕ, (e n).1 = ZFSet.pair (natZF n.unpair.1) (natZF n.unpair.2) :=
    fun _ ↦ rfl
  have he_lt : ∀ m n : ℕ, ZFSet.pair (e m).1 (e n).1 ∈ R ↔ m < n := fun m n ↦ by
    rw [he_val, he_val, ZFSet.mem_sep]
    refine ⟨fun ⟨_, u₁, _, v₁, _, u₂, _, v₂, _, hp, hlt⟩ ↦ ?_, fun hmn ↦ ?_⟩
    · obtain ⟨hp₁, hp₂⟩ := ZFSet.pair_injective hp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₂
      simp only [pairLtZF, mem_natZF_iff, eq_natZF_iff] at hlt
      rw [← Nat.pair_unpair m, ← Nat.pair_unpair n]
      exact (nat_pair_lt_iff _ _ _ _).mpr hlt
    · refine ⟨ZFSet.pair_mem_prod.mpr ⟨(e m).2, (e n).2⟩, _, natZF_mem_omega _, _,
          natZF_mem_omega _, _, natZF_mem_omega _, _, natZF_mem_omega _, rfl, ?_⟩
      simp only [pairLtZF, mem_natZF_iff, eq_natZF_iff]
      rw [← Nat.pair_unpair m, ← Nat.pair_unpair n] at hmn
      exact (nat_pair_lt_iff _ _ _ _).mp hmn
  have hRrel : (fun x y : ↥W ↦ ZFSet.pair x.1 y.1 ∈ R) = Function.onFun (· < ·) e.symm := by
    ext x y; change ZFSet.pair x.1 y.1 ∈ R ↔ e.symm x < e.symm y
    have hx : (e (e.symm x)).1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have hy : (e (e.symm y)).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [← hx, ← hy, he_lt]
  have hwo : IsWellOrder ↥W (fun x y ↦ ZFSet.pair x.1 y.1 ∈ R) :=
    hRrel ▸ e.symm.injective.isWellOrder _
  obtain ⟨ξ, _, f, hfM, hrel⟩ := hM.exists_ord_relIso hWM hRM hwo
  let gAmb := mapToZFFunc (fun z : ↥(Ordinal.omega0.toZFSet) ↦
    e (natEquivOmega.symm ⟨z.1, by rw [ZFSet.omega_eq_toZFSet_omega0]; exact z.2⟩))
  have hIsoAmb : ZFSet.IsZFOrdRelIso gAmb Ordinal.omega0.toZFSet W R := by
    refine ZFSet.isZFOrdRelIso_iff.mpr ⟨ZFSet.isOrdinal_toZFSet Ordinal.omega0,
      isFunc_mapToZFFunc _, fun w hw ↦ ?_, fun u₁ hu₁ u₂ hu₂ v₁ _ v₂ _ h₁ h₂ ↦ ?_⟩
    · let n := e.symm ⟨w, hw⟩
      have hnsym : natEquivOmega.symm ⟨natZF n, natZF_mem_omega n⟩ = n :=
        natEquivOmega.symm_apply_eq.mpr rfl
      have hmem_ord : natZF n ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_omega0.mpr ⟨n, rfl⟩)
      exact ⟨natZF n, hmem_ord, mem_mapToZFFunc.mpr ⟨⟨natZF n, hmem_ord⟩,
        congrArg (ZFSet.pair _) (by
          dsimp only; rw [hnsym]
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)).symm)⟩⟩
    · obtain ⟨z₁, hz₁⟩ := mem_mapToZFFunc.mp h₁; obtain ⟨z₂, hz₂⟩ := mem_mapToZFFunc.mp h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hz₁; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hz₂
      have h1ω : z₁.1 ∈ ZFSet.omega := by rw [ZFSet.omega_eq_toZFSet_omega0]; exact hu₁
      have h2ω : z₂.1 ∈ ZFSet.omega := by rw [ZFSet.omega_eq_toZFSet_omega0]; exact hu₂
      obtain ⟨m, hm⟩ := mem_omega_iff_natZF.mp h1ω
      obtain ⟨n, hn⟩ := mem_omega_iff_natZF.mp h2ω
      have hm' : natEquivOmega.symm ⟨z₁.1, h1ω⟩ = m :=
        natEquivOmega.symm_apply_eq.mpr (Subtype.ext hm)
      have hn' : natEquivOmega.symm ⟨z₂.1, h2ω⟩ = n :=
        natEquivOmega.symm_apply_eq.mpr (Subtype.ext hn)
      rw [hm', hn', he_lt, hm, hn, mem_natZF_iff]
  have hξEq : ξ.toZFSet = ZFSet.omega.{u} :=
    (ZFSet.IsZFOrdRelIso.unique hrel hIsoAmb).1.trans ZFSet.omega_eq_toZFSet_omega0.symm
  have hfBij : ZFSet.IsZFBijection ZFSet.omega W f := hξEq ▸ hrel.isZFBijection
  exact (equipotent_iff.mpr ⟨f, hfM, hfBij⟩).symm hM hrud.omega_mem hWM

private lemma isDef_isZFBijection (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ t₃ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) (ht₃ : IsDefTerm M k t₃) :
    ZFClass.IsDef M k (fun xs ↦ ZFSet.IsZFBijection (t₁ xs) (t₂ xs) (t₃ xs)) := by
  let htr := hM.isTransitiveClass
  have hdInj : ZFClass.IsDef M k (fun xs ↦ ∀ a₁ ∈ t₁ xs, ∀ a₂ ∈ t₁ xs, ∀ b ∈ t₂ xs,
      ZFSet.pair a₁ b ∈ t₃ xs → ZFSet.pair a₂ b ∈ t₃ xs → a₁ = a₂) :=
    ht₁.ball htr <| ht₁.lift.ball htr <| ht₂.lift.lift.ball htr <|
      ((((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
       (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
        (isDefTerm_var 2).eq (isDefTerm_var 1))
  have hdSurj : ZFClass.IsDef M k (fun xs ↦ ∀ b ∈ t₂ xs, ∃ a ∈ t₁ xs, ZFSet.pair a b ∈ t₃ xs) :=
    ht₂.ball htr <| ht₁.lift.bex htr <|
      ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem ht₃.lift.lift
  refine (((ht₁.isFunc hM ht₂ ht₃).and hdInj).and hdSurj).congr fun _ ↦ ?_
  rw [ZFSet.isZFBijection_iff]
  exact ⟨fun ⟨hfn, hinj, hsurj⟩ ↦ ⟨⟨hfn, fun a₁ ha₁ a₂ ha₂ b _ ↦ hinj a₁ ha₁ a₂ ha₂ b⟩, hsurj⟩,
    fun ⟨⟨hfn, hinj⟩, hsurj⟩ ↦ ⟨hfn, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
      hinj a₁ ha₁ a₂ ha₂ b (ZFSet.pair_mem_prod.mp (hfn.1 h₁)).2 h₁ h₂, hsurj⟩⟩

private lemma cardLE_sUnion_omega_of_satisfiesCountableACFin (hM : M.IsZFModel)
    (hAC : SatisfiesCountableACFin M) {x : ZFSet.{u}} (hxM : x ∈ M)
    (hle : CardLE M x ZFSet.omega.{u}) (hfin : ∀ a ∈ x, Finite ↥a) :
    CardLE M (ZFSet.sUnion x) ZFSet.omega.{u} := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let x' := x \ {∅}
  have hx'M : x' ∈ M := hrud.sdiff_mem hxM (hrud.singleton_mem hrud.empty_mem)
  have hx'sub : x' ⊆ x := fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1
  have hsUnionEq : ZFSet.sUnion x' = ZFSet.sUnion x := ZFSet.ext fun z ↦
    ⟨fun hz ↦ let ⟨a, ha, hza⟩ := ZFSet.mem_sUnion.mp hz
       ZFSet.mem_sUnion.mpr ⟨a, hx'sub ha, hza⟩,
     fun hz ↦ let ⟨a, ha, hza⟩ := ZFSet.mem_sUnion.mp hz
       ZFSet.mem_sUnion.mpr ⟨a, ZFSet.mem_sdiff.mpr ⟨ha, fun h0 ↦
         ZFSet.notMem_empty z (ZFSet.mem_singleton.mp h0 ▸ hza)⟩, hza⟩⟩
  rw [← hsUnionEq]; let U := ZFSet.sUnion x'; have hUM : U ∈ M := hrud.sUnion_mem hx'M
  by_cases hfinX : Finite ↥x'
  · have hfinU : Finite ↥U := finite_sUnion hfinX fun a ha ↦ hfin a (hx'sub ha)
    let m := Nat.card ↥U; have hmM : natZF.{u} m ∈ M := hrud.natCast_toZFSet_mem m
    have hsub : CardLE M (natZF.{u} m) ZFSet.omega.{u} :=
      cardLE_of_subset hM hmM hrud.omega_mem fun z hz ↦ by
        obtain ⟨i, hi⟩ := (finEquivNatZF m).surjective ⟨z, hz⟩
        exact (show (finEquivNatZF.{u} m i).1 = z from congrArg Subtype.val hi) ▸
          natZF_mem_omega i.1
    exact ((equipotent_natCast_ncard hM hUM hfinU).symm hM hmM hUM).cardLE.trans
      hM hUM hmM hrud.omega_mem hsub
  · have hinfX : Infinite ↥x' := not_finite_iff_infinite.mp hfinX
    have hx'le : CardLE M x' ZFSet.omega.{u} :=
      (cardLE_of_subset hM hx'M hxM hx'sub).trans hM hx'M hxM hrud.omega_mem hle
    obtain ⟨e, heM, he⟩ := equipotent_iff.mp
      (equipotent_omega_of_cardLE_omega_of_infinite hM hx'M hx'le hinfX)
    let P₀ := (ZFSet.omega.prod U).powerset.sep (· ∈ M)
    have hP₀M : P₀ ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hrud.omega_mem hUM)
    let UB := P₀.powerset.sep (· ∈ M); have hUBM : UB ∈ M := hM.satisfiesPowerset P₀ hP₀M
    let bijTerm : (Fin 1 → M) → ZFSet.{u} := fun xs ↦
      P₀.sep (fun f ↦ ∃ a ∈ x', ZFSet.pair (xs 0).1 a ∈ e ∧
        ∃ m ∈ ZFSet.omega, ZFSet.IsZFBijection m a f)
    have hdefBij : IsDefTerm M 1 bijTerm := (isDefTerm_const hP₀M).sep hM <|
      (isDefTerm_const hx'M).bex htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const heM)).and <|
        (isDefTerm_const hrud.omega_mem).bex htr <|
          isDef_isZFBijection hM (isDefTerm_var 0) (isDefTerm_var 1) (isDefTerm_var 2)
    obtain ⟨famB, hfamBM, hfamBFn, hfamB_iff⟩ := exists_func_of_isDefTerm hM hrud.omega_mem hUBM
      hdefBij fun _ _ ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hdefBij.1 _⟩
    have hBval : ∀ {n B} (hn : n ∈ ZFSet.omega), ZFSet.pair n B ∈ famB →
        B = bijTerm ![⟨n, hrud.mem_of_mem_omega hn⟩] :=
      fun {n B} hn hB ↦ (hfamB_iff ⟨n, hrud.mem_of_mem_omega hn⟩ hn B).mp hB
    have hBfin : ∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ famB → Finite ↥B := by
      intro i hi B hiB
      obtain ⟨a, hia, _⟩ := he.1.2 i hi
      have ha : a ∈ x' := (ZFSet.pair_mem_prod.mp (he.1.1 hia)).2
      have hfa : Finite ↥a := hfin a (hx'sub ha)
      let m := Nat.card ↥a
      have hBfn : ∀ f ∈ B, ZFSet.IsFunc (natZF m) a f := fun f hf ↦ by
        rw [hBval hi hiB] at hf
        obtain ⟨hfP, a', _, hia', k, hkω, hbij⟩ := ZFSet.mem_sep.mp hf
        have haEq : a' = a := (he.1.2 i hi).unique hia' hia
        obtain ⟨k₀, rfl⟩ := mem_omega_iff_natZF.mp hkω
        have hbij' : ZFSet.IsZFBijection (k₀ : Ordinal.{u}).toZFSet a f := haEq ▸ hbij
        have hkEq : k₀ = m := (ncard_eq_of_equipotent_natCast (n := k₀)
          (equipotent_iff.mpr ⟨f, (ZFSet.mem_sep.mp hfP).2, hbij'⟩)).symm
        exact hkEq ▸ haEq ▸ hbij.1
      let toFun : ↥B → (↥(natZF m) → ↥a) := fun f ↦ zfFuncToMap (hBfn f.1 f.2)
      have hinj : Function.Injective toFun := fun f₁ f₂ h ↦ Subtype.ext <|
        (mapToZFFunc_zfFuncToMap (hBfn f₁.1 f₁.2)).symm.trans <|
          (congrArg mapToZFFunc h).trans (mapToZFFunc_zfFuncToMap (hBfn f₂.1 f₂.2))
      have _ : Finite ↥(natZF m) := Finite.of_equiv _ (finEquivNatZF m)
      have _ : Finite ↥a := hfa
      exact Finite.of_injective toFun hinj
    obtain ⟨g, hgM, hg, hgmem⟩ :=
      (satisfiesCountableACFin_iff_forall_disjoint_omega_family hM).mp hAC UB famB hfamBM hfamBFn
        (fun i hi B hiB h0 ↦ by
          obtain ⟨a, hia, _⟩ := he.1.2 i hi
          have ha : a ∈ x' := (ZFSet.pair_mem_prod.mp (he.1.1 hia)).2
          let m := Nat.card ↥a
          obtain ⟨f, hfM, hbij⟩ := equipotent_iff.mp
            (equipotent_natCast_ncard hM (htr.mem_of_mem hx'M ha) (hfin a (hx'sub ha)))
          have hfP : f ∈ P₀ := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun q hq ↦
            let ⟨k, hk, z, hz, hqEq⟩ := ZFSet.mem_prod.mp (hbij.1.1 hq)
            hqEq ▸ ZFSet.pair_mem_prod.mpr
              ⟨mem_omega_of_mem_mem_omega (natZF_mem_omega m) hk,
               ZFSet.mem_sUnion.mpr ⟨a, ha, hz⟩⟩, hfM⟩
          have hfB : f ∈ bijTerm ![⟨i, hrud.mem_of_mem_omega hi⟩] :=
            ZFSet.mem_sep.mpr ⟨hfP, a, ha, hia, natZF m, natZF_mem_omega m, hbij⟩
          exact ZFSet.notMem_empty f (h0 ▸ (hBval hi hiB).symm ▸ hfB))
        hBfin
        (fun i hi j hj hij B₁ B₂ hiB₁ hjB₂ ↦ by
          ext f; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hf₁, hf₂⟩
          rw [hBval hi hiB₁] at hf₁; rw [hBval hj hjB₂] at hf₂
          obtain ⟨_, a₁, _, hia₁, m₁, _, hbij₁⟩ := ZFSet.mem_sep.mp hf₁
          obtain ⟨_, a₂, _, hja₂, m₂, _, hbij₂⟩ := ZFSet.mem_sep.mp hf₂
          have haEq : a₁ = a₂ := ZFSet.ext fun z ↦
            ⟨fun hz ↦ let ⟨u, _, huz⟩ := hbij₁.2.2 z hz
              (ZFSet.pair_mem_prod.mp (hbij₂.1.1 huz)).2,
             fun hz ↦ let ⟨u, _, huz⟩ := hbij₂.2.2 z hz
              (ZFSet.pair_mem_prod.mp (hbij₁.1.1 huz)).2⟩
          exact hij (he.2.1 i hi j hj a₂ (haEq ▸ hia₁) hja₂))
    let UB_B := (zfRange famB).sUnion
    have hUB_BM : UB_B ∈ M := hrud.sUnion_mem (zfRange_mem hM hfamBM)
    let W := ZFSet.omega.{u}.prod ZFSet.omega.{u}
    have hWM : W ∈ M := hrud.prod_mem hrud.omega_mem hrud.omega_mem
    let hasElemAt : ZFSet.{u} → ZFSet.{u} → Prop := fun u n ↦
      ∃ a ∈ x', ZFSet.pair n a ∈ e ∧ u ∈ a
    have hdefAt : ZFClass.IsDef M 2 (fun xs ↦ hasElemAt (xs 1).1 (xs 0).1) :=
      (isDefTerm_const hx'M).bex htr <|
        (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const heM)).and
          ((isDefTerm_var 2).mem (isDefTerm_var 0))
    let Rj : ZFSet.{u} → ZFSet.{u} → Prop := fun u q ↦
      ∃ n ∈ ZFSet.omega, ∃ f ∈ UB_B, ∃ k ∈ ZFSet.omega,
        q = ZFSet.pair n k ∧ hasElemAt u n ∧ ZFSet.pair n f ∈ g ∧ ZFSet.pair k u ∈ f ∧
          ∀ n' ∈ n, ¬ hasElemAt u n'
    let j := (U.prod W).sep (fun p ↦ ∃ u ∈ U, ∃ q ∈ W, p = ZFSet.pair u q ∧ Rj u q)
    have hjM : j ∈ M := sep_graph_mem hM hUM hWM (R := Rj) <|
      (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hUB_BM).bex htr <|
      (isDefTerm_const hrud.omega_mem).bex htr <|
        ((isDefTerm_var 3).eq ((isDefTerm_var 2).pair hM (isDefTerm_var 0))).and <|
        (hdefAt.relabel ![2, 4]).and <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hgM)).and <|
        (((isDefTerm_var 0).pair hM (isDefTerm_var 4)).mem (isDefTerm_var 1)).and <|
        (isDefTerm_var 2).ball htr (hdefAt.relabel ![0, 5]).not
    have hjInj : ZFSet.IsZFInjection U W j := by
      refine ⟨⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ q h₁ h₂ ↦ ?_⟩
      · obtain ⟨a_ex, ha_ex, hua_ex⟩ := ZFSet.mem_sUnion.mp hu
        obtain ⟨i_ex, hi_ex, hia_ex⟩ := he.2.2 a_ex ha_ex
        obtain ⟨m_ex, rfl⟩ := mem_omega_iff_natZF.mp hi_ex
        classical
        have hex : ∃ m : ℕ, hasElemAt u (natZF m) := ⟨m_ex, a_ex, ha_ex, hia_ex, hua_ex⟩
        let n₀ := Nat.find hex
        obtain ⟨a₀, ha₀, hn₀a₀, hua₀⟩ := Nat.find_spec hex
        obtain ⟨B₀, hB₀, _⟩ := hfamBFn.2 (natZF n₀) (natZF_mem_omega n₀)
        obtain ⟨f₀, hf₀, _⟩ := hg.2 (natZF n₀) (natZF_mem_omega n₀)
        have hf₀B : f₀ ∈ bijTerm ![⟨natZF n₀, hrud.mem_of_mem_omega (natZF_mem_omega n₀)⟩] :=
          hBval (natZF_mem_omega n₀) hB₀ ▸ hgmem _ (natZF_mem_omega n₀) B₀ f₀ hB₀ hf₀
        obtain ⟨_, a₀', _, hn₀a₀', m₀, hm₀ω, hbij₀⟩ := ZFSet.mem_sep.mp hf₀B
        have ha₀Eq : a₀' = a₀ := (he.1.2 (natZF n₀) (natZF_mem_omega n₀)).unique hn₀a₀' hn₀a₀
        obtain ⟨k₀, hk₀m, hk₀u⟩ := hbij₀.2.2 u (ha₀Eq ▸ hua₀)
        have hk₀ω : k₀ ∈ ZFSet.omega := mem_omega_of_mem_mem_omega hm₀ω hk₀m
        have hf₀U : f₀ ∈ UB_B := ZFSet.mem_sUnion.mpr
          ⟨B₀, mem_zfRange.mpr ⟨natZF n₀, hB₀⟩, hgmem _ (natZF_mem_omega n₀) B₀ f₀ hB₀ hf₀⟩
        have hmin₀ : ∀ n' ∈ natZF.{u} n₀, ¬ hasElemAt u n' := fun n' hn' ↦ by
          obtain ⟨k', rfl⟩ := mem_omega_iff_natZF.mp
            (mem_omega_of_mem_mem_omega (natZF_mem_omega n₀) hn')
          exact Nat.find_min hex (mem_natZF_iff.mp hn')
        refine ⟨ZFSet.pair (natZF n₀) k₀, (mem_sep_pair_iff (R := Rj) hu
            (ZFSet.pair_mem_prod.mpr ⟨natZF_mem_omega n₀, hk₀ω⟩)).mpr
            ⟨natZF n₀, natZF_mem_omega n₀, f₀, hf₀U, k₀, hk₀ω, rfl,
              ⟨a₀, ha₀, hn₀a₀, hua₀⟩, hf₀, hk₀u, hmin₀⟩, fun q' hq' ↦ ?_⟩
        obtain ⟨n', hn'ω, f', _, k', _, rfl, hat', hf'g, hk'u, hmin'⟩ :=
          (mem_sep_pair_iff (R := Rj) hu
            (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hq').1).2).mp hq'
        obtain ⟨n₁, rfl⟩ := mem_omega_iff_natZF.mp hn'ω
        have hnEq : n₁ = n₀ := by
          rcases lt_trichotomy n₁ n₀ with hlt | rfl | hgt
          · exact (Nat.find_min hex hlt hat').elim
          · rfl
          · exact (hmin' (natZF n₀) (mem_natZF_iff.mpr hgt) ⟨a₀, ha₀, hn₀a₀, hua₀⟩).elim
        subst hnEq
        have hfEq : f' = f₀ := (hg.2 (natZF n₀) (natZF_mem_omega n₀)).unique hf'g hf₀
        have hk'dom : k' ∈ m₀ := (ZFSet.pair_mem_prod.mp (hbij₀.1.1 (hfEq ▸ hk'u))).1
        exact congrArg (ZFSet.pair (natZF n₀)) (hbij₀.2.1 k' hk'dom k₀ hk₀m u (hfEq ▸ hk'u) hk₀u)
      · obtain ⟨n₁, hn₁ω, f₁, _, k₁, _, hq₁, _, hf₁g, hk₁u, _⟩ :=
          (mem_sep_pair_iff (R := Rj) hu₁
            (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h₁).1).2).mp h₁
        obtain ⟨n₂, hn₂ω, f₂, _, k₂, _, hq₂, _, hf₂g, hk₂u, _⟩ :=
          (mem_sep_pair_iff (R := Rj) hu₂
            (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h₂).1).2).mp h₂
        obtain ⟨hnEq, hkEq⟩ := ZFSet.pair_injective (hq₁.symm.trans hq₂)
        have hfEq : f₁ = f₂ := (hg.2 n₁ hn₁ω).unique hf₁g (hnEq ▸ hf₂g)
        obtain ⟨B₁, hB₁, _⟩ := hfamBFn.2 n₁ hn₁ω
        have hf₁B : f₁ ∈ bijTerm ![⟨n₁, hrud.mem_of_mem_omega hn₁ω⟩] :=
          hBval hn₁ω hB₁ ▸ hgmem n₁ hn₁ω B₁ f₁ hB₁ hf₁g
        obtain ⟨_, _, _, _, m₁, _, hbij₁⟩ := ZFSet.mem_sep.mp hf₁B
        exact (hbij₁.1.2 k₁ (ZFSet.pair_mem_prod.mp (hbij₁.1.1 hk₁u)).1).unique hk₁u
          (hfEq ▸ hkEq ▸ hk₂u)
    exact (cardLE_iff.mpr ⟨j, hjM, hjInj⟩).trans hM hUM hWM hrud.omega_mem
      (omega_prod_omega_equipotent_omega hM).cardLE

/-- Under $\mathsf{AC}_{\mathrm{fin}}^\omega$, the union of a countable family of finite sets in
`M` is well-orderable inside `M`. -/
theorem countable_sUnion_wellOrderable_of_satisfiesCountableACFin (hM : M.IsZFModel)
    (hAC : SatisfiesCountableACFin M) {x : ZFSet.{u}} (hxM : x ∈ M)
    (hx : CardLE M x ZFSet.omega.{u}) (hfin : ∀ a ∈ x, Finite ↥a) :
    IsZFWellOrderable M (ZFSet.sUnion x) :=
  isZFWellOrderable_of_cardLE_local hM (hM.isRudimentaryClosed.sUnion_mem hxM)
    hM.isRudimentaryClosed.omega_mem
    (cardLE_sUnion_omega_of_satisfiesCountableACFin hM hAC hxM hx hfin)
    (isZFWellOrderable_omega hM)

private lemma hasChoiceFunc_of_isZFWellOrderable_sUnion (hM : M.IsZFModel) (hxM : x ∈ M)
    (h0x : (∅ : ZFSet.{u}) ∉ x) (hwo : IsZFWellOrderable M (ZFSet.sUnion x)) :
    HasChoiceFunc M x := by
  let hUM := hM.isRudimentaryClosed.sUnion_mem hxM
  obtain ⟨R, hRM, hwoR⟩ := (isZFWellOrderable_iff_exists_wellOrder hM hUM).mp hwo
  let Rc : ZFSet.{u} → ZFSet.{u} → Prop := fun a z ↦
    z ∈ a ∧ ∀ z' ∈ a, z' ≠ z → ZFSet.pair z z' ∈ R
  let c := (x.prod x.sUnion).sep (fun p ↦ ∃ a ∈ x, ∃ z ∈ x.sUnion, p = ZFSet.pair a z ∧ Rc a z)
  have hcM : c ∈ M := sep_graph_mem hM hxM hUM (R := Rc) <|
    ((isDefTerm_var 0).mem (isDefTerm_var 1)).and <|
      (isDefTerm_var 1).ball hM.isTransitiveClass <|
        ((isDefTerm_var 0).eq (isDefTerm_var 1)).not.imp <|
          ((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hRM)
  refine hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦ ?_⟩,
    fun a ha z haz ↦ (mem_sep_pair_iff (R := Rc) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp haz).1).2).mp haz |>.1⟩
  obtain ⟨z_ex, hza_ex⟩ := (ZFSet.eq_empty_or_nonempty a).resolve_left fun h ↦ h0x (h ▸ ha)
  let S : Set ↥x.sUnion := {u | u.1 ∈ a}
  have hSne : S.Nonempty := ⟨⟨z_ex, ZFSet.mem_sUnion.mpr ⟨a, ha, hza_ex⟩⟩, hza_ex⟩
  obtain ⟨z, hzS, hzmin⟩ := hwoR.wf.has_min S hSne
  refine ⟨z.1, (mem_sep_pair_iff (R := Rc) ha z.2).mpr ⟨hzS, fun z' hz' hne ↦ ?_⟩,
    fun y hy ↦ ?_⟩
  · let u' : ↥x.sUnion := ⟨z', ZFSet.mem_sUnion.mpr ⟨a, ha, hz'⟩⟩
    by_contra hnot
    exact hne (congrArg Subtype.val
      (hwoR.trichotomous z u' hnot fun hgt ↦ hzmin u' hz' hgt)).symm
  · obtain ⟨hyA, hymin⟩ := (mem_sep_pair_iff (R := Rc) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hy).1).2).mp hy
    by_contra hne
    exact hzmin ⟨y, (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hy).1).2⟩ hyA
      (hymin z.1 hzS fun h ↦ hne h.symm)

/-- Equivalence between $\mathsf{AC}_{\mathrm{fin}}^\omega$ and the countable union of finite sets
principle. -/
theorem satisfiesCountableACFin_iff_countableUnionFinite (hM : M.IsZFModel) :
    SatisfiesCountableACFin M ↔ SatisfiesCountableUnionFinite M := by
  refine ⟨fun hAC ↦ satisfiesCountableUnionFinite_iff.mpr fun x hxM hle hfin ↦
      cardLE_sUnion_omega_of_satisfiesCountableACFin hM hAC hxM hle hfin, fun hUF ↦ ?_⟩
  rw [satisfiesCountableACFin_iff]
  intro x hxM heqv h0x hfin
  have hxle : CardLE M x ZFSet.omega.{u} :=
    (heqv.symm hM hM.isRudimentaryClosed.omega_mem hxM).cardLE
  exact hasChoiceFunc_of_isZFWellOrderable_sUnion hM hxM h0x
    (isZFWellOrderable_of_cardLE_local hM (hM.isRudimentaryClosed.sUnion_mem hxM)
      hM.isRudimentaryClosed.omega_mem (hUF x hxM hxle hfin) (isZFWellOrderable_omega hM))

/-! ### 5. Dedekind-Finiteness of $\bigcup A_n$ Without Partial Choice -/

/-- If a family `x ∈ M` of finite sets has no partial choice function in `M`, then `⋃ x` is
Dedekind-finite inside `M`. -/
theorem isZFDedekindFinite_sUnion_of_not_hasPartialChoiceFunc (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hxM : x ∈ M) (hfin : ∀ a ∈ x, Finite ↥a) (hno : ¬ HasPartialChoiceFunc M x) :
    IsZFDedekindFinite M (ZFSet.sUnion x) := by
  rw [isZFDedekindFinite_iff]; intro hle
  obtain ⟨f, hfM, hf⟩ := cardLE_iff.mp hle
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let y := x.sep (fun a ↦ ∃ n ∈ ZFSet.omega, ∃ z ∈ a, ZFSet.pair n z ∈ f)
  have hyM : y ∈ M := sep_mem_of_isDef hM hxM <|
    (isDefTerm_const hrud.omega_mem).bex htr <|
      (isDefTerm_var 1).bex htr <|
        ((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfM)
  have hyx : y ⊆ x := ZFSet.sep_subset
  have hyInf : Infinite ↥y := by
    by_contra hnot
    have hfinY : Finite ↥y := not_infinite_iff_finite.mp hnot
    have hfinU : Finite ↥(ZFSet.sUnion y) := finite_sUnion hfinY fun a ha ↦ hfin a (hyx ha)
    let toU : ℕ → ↥(ZFSet.sUnion y) := fun n ↦
      let zn := zfFuncToMap hf.1 ⟨natZF n, natZF_mem_omega n⟩
      let ha := ZFSet.mem_sUnion.mp zn.2
      ⟨zn.1, ZFSet.mem_sUnion.mpr ⟨Classical.choose ha,
        ZFSet.mem_sep.mpr ⟨(Classical.choose_spec ha).1, natZF n, natZF_mem_omega n, zn.1,
          (Classical.choose_spec ha).2, pair_zfFuncToMap_mem hf.1 ⟨natZF n, natZF_mem_omega n⟩⟩,
        (Classical.choose_spec ha).2⟩⟩
    have hinj : Function.Injective toU := fun m n hmn ↦ natZF_injective <|
      hf.2 (natZF m) (natZF_mem_omega m) (natZF n) (natZF_mem_omega n) (toU m).1
        (pair_zfFuncToMap_mem hf.1 ⟨natZF m, natZF_mem_omega m⟩)
        ((congrArg Subtype.val hmn).symm ▸
          pair_zfFuncToMap_mem hf.1 ⟨natZF n, natZF_mem_omega n⟩)
    exact @not_finite ℕ inferInstance (Finite.of_injective toU hinj)
  let Rc : ZFSet.{u} → ZFSet.{u} → Prop := fun a z ↦
    z ∈ a ∧ ∃ n ∈ ZFSet.omega, ZFSet.pair n z ∈ f ∧ ∀ n' ∈ n, ∀ z' ∈ a, ZFSet.pair n' z' ∉ f
  let c := (y.prod y.sUnion).sep (fun p ↦ ∃ a ∈ y, ∃ z ∈ y.sUnion, p = ZFSet.pair a z ∧ Rc a z)
  have hcM : c ∈ M := sep_graph_mem hM hyM (hrud.sUnion_mem hyM) (R := Rc) <|
    ((isDefTerm_var 0).mem (isDefTerm_var 1)).and <|
      (isDefTerm_const hrud.omega_mem).bex htr <|
        (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hfM)).and <|
        (isDefTerm_var 0).ball htr <|
          (isDefTerm_var 3).ball htr <|
            (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfM)).not
  refine hno (hasPartialChoiceFunc_iff.mpr ⟨y, hyM, hyx, hyInf,
    hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦ ?_⟩,
      fun a ha z haz ↦ (mem_sep_pair_iff (R := Rc) ha
        (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp haz).1).2).mp haz |>.1⟩⟩)
  obtain ⟨_, n_ex, hn_exω, z_ex, hz_ex, hnz_ex⟩ := ZFSet.mem_sep.mp ha
  obtain ⟨m_ex, rfl⟩ := mem_omega_iff_natZF.mp hn_exω
  classical
  have hex : ∃ m : ℕ, ∃ z ∈ a, ZFSet.pair (natZF m) z ∈ f := ⟨m_ex, z_ex, hz_ex, hnz_ex⟩
  let m₀ := Nat.find hex
  obtain ⟨z₀, hz₀a, hm₀z₀⟩ := Nat.find_spec hex
  have hz₀U : z₀ ∈ y.sUnion := ZFSet.mem_sUnion.mpr ⟨a, ha, hz₀a⟩
  have hmin₀ : ∀ n' ∈ natZF.{u} m₀, ∀ z' ∈ a, ZFSet.pair n' z' ∉ f := fun n' hn' z' hz' ↦ by
    obtain ⟨k', rfl⟩ := mem_omega_iff_natZF.mp
      (mem_omega_of_mem_mem_omega (natZF_mem_omega m₀) hn')
    exact fun hkf ↦ Nat.find_min hex (mem_natZF_iff.mp hn') ⟨z', hz', hkf⟩
  refine ⟨z₀, (mem_sep_pair_iff (R := Rc) ha hz₀U).mpr
      ⟨hz₀a, natZF m₀, natZF_mem_omega m₀, hm₀z₀, hmin₀⟩, fun z' hz' ↦ ?_⟩
  obtain ⟨hz'a, n', hn'ω, hn'z', hmin'⟩ := (mem_sep_pair_iff (R := Rc) ha
    (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'
  obtain ⟨m₁, rfl⟩ := mem_omega_iff_natZF.mp hn'ω
  have hmEq : m₁ = m₀ := by
    rcases lt_trichotomy m₁ m₀ with hlt | rfl | hgt
    · exact (Nat.find_min hex hlt ⟨z', hz'a, hn'z'⟩).elim
    · rfl
    · exact (hmin' (natZF m₀) (mem_natZF_iff.mpr hgt) z₀ hz₀a hm₀z₀).elim
  subst hmEq
  exact (hf.1.2 (natZF m₀) (natZF_mem_omega m₀)).unique hn'z' hm₀z₀

/-- Range-union form of `isZFDedekindFinite_sUnion_of_not_hasPartialChoiceFunc` for an indexed
family `fam ∈ M`. -/
theorem isZFDedekindFinite_zfRange_sUnion_of_not_hasPartialChoiceFunc (hM : M.IsZFModel)
    {I U fam : ZFSet.{u}} (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hfin : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam)) :
    IsZFDedekindFinite M (zfRange fam).sUnion :=
  isZFDedekindFinite_sUnion_of_not_hasPartialChoiceFunc hM (zfRange_mem hM hfamM)
    (fun A hA ↦ let ⟨i, hiA⟩ := mem_zfRange.mp hA
      hfin i (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1 A hiA)
    hno

/-- Indexed non-partial-choice form of `isZFDedekindFinite_sUnion_of_not_hasPartialChoiceFunc`
for a family `fam ∈ M`. -/
theorem isZFDedekindFinite_zfRange_sUnion_of_not_exists_indexed_partial_choice
    (hM : M.IsZFModel) {I U fam : ZFSet.{u}} (hIM : I ∈ M) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc I U fam)
    (hfin : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hno : ¬ ∃ J ∈ M, J ⊆ I ∧ Infinite ↥J ∧
      ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
        ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A) :
    IsZFDedekindFinite M (zfRange fam).sUnion :=
  isZFDedekindFinite_zfRange_sUnion_of_not_hasPartialChoiceFunc hM hfamM hfam hfin
    fun hp ↦ hno (indexed_partial_choice_of_hasPartialChoiceFunc hM hIM hfamM hfam hp)

attribute [nolint defsWithUnderscore] SatisfiesCountableUnionFinite

end Papers.arxiv_2309_06116
