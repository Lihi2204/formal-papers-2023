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

public import Papers.arxiv_2309_06116.ChoicePrinciples
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Section 3 & Section 4: BFS Distance Layers, Graph Countability, and König's Lemma

Choice-free $\mathsf{ZF}$ BFS distance-layer infrastructure, countability and well-orderability of
infinite locally finite connected graphs under $\mathsf{AC}_{\mathrm{fin}}^\omega$, and the
equivalence between König's infinity lemma (`SatisfiesKonigRayChoice M`) and
$\mathsf{AC}_{\mathrm{fin}}^\omega$ (`SatisfiesCountableACFin M`), from Sections 2, 3, and 4 of
Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper
colorings, and covering properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved in
an arbitrary transitive $\mathsf{ZF}$ model under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {V E r k u v n : ZFSet.{u}}

/-! ### 0. Internal Definable-Term Combinators and Finite-Function Helpers -/

private lemma vecCons_comp_succ {α : Type*} {m : ℕ} (a : α) (xs : Fin m → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsDefTerm (M : ZFClass.{u}) (m : ℕ) (t : (Fin m → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (m + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma isDefTerm_var {m : ℕ} (i : Fin m) : IsDefTerm M m (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma isDefTerm_const {m : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) :
    IsDefTerm M m (fun _ ↦ c) := ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsDefTerm.lift {m : ℕ} {t : (Fin m → M) → ZFSet.{u}} (ht : IsDefTerm M m t) :
    IsDefTerm M (m + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin m ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsDefTerm.atVar {m : ℕ} {t : (Fin 1 → M) → ZFSet.{u}}
    (ht : IsDefTerm M 1 t) (i : Fin m) : IsDefTerm M m (fun xs ↦ t ![xs i]) :=
  ⟨fun xs ↦ ht.1 ![xs i], (ht.2.relabel ![0, i.succ]).congr fun xs ↦ by
    rw [show (xs ∘ ![0, i.succ]) ∘ Fin.succ = ![xs i.succ] from
      funext fun j ↦ Subsingleton.elim j 0 ▸ rfl]; rfl⟩

private lemma isDef_comp2 {m : ℕ} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M 2 (fun xs ↦ P (xs 0).1 (xs 1).1))
    {t₀ t₁ : (Fin m → M) → ZFSet.{u}} (ht₀ : IsDefTerm M m t₀) (ht₁ : IsDefTerm M m t₁) :
    ZFClass.IsDef M m (fun xs ↦ P (t₀ xs) (t₁ xs)) :=
  (ZFClass.IsDef.ex (ht₀.2.and (ZFClass.IsDef.ex (ht₁.lift.2.and (hP.relabel ![1, 0]))))).congr
    fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        vecCons_comp_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₀.1 xs⟩, rfl, ⟨_, ht₁.1 xs⟩, rfl, h⟩,
        fun ⟨_, h₀, _, h₁, hp⟩ ↦ h₀ ▸ h₁ ▸ hp⟩

private lemma isDef_comp3 {m : ℕ} {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M 3 (fun xs ↦ P (xs 0).1 (xs 1).1 (xs 2).1))
    {t₀ t₁ t₂ : (Fin m → M) → ZFSet.{u}}
    (ht₀ : IsDefTerm M m t₀) (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) :
    ZFClass.IsDef M m (fun xs ↦ P (t₀ xs) (t₁ xs) (t₂ xs)) :=
  (ZFClass.IsDef.ex (ht₀.2.and (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex
    (ht₂.lift.lift.2.and (hP.relabel ![2, 1, 0]))))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_comp_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₀.1 xs⟩, rfl, ⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, h⟩,
        fun ⟨_, h₀, _, h₁, _, h₂, hp⟩ ↦ h₀ ▸ h₁ ▸ h₂ ▸ hp⟩

private lemma isDef_comp4 {m : ℕ} {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M 4 (fun xs ↦ P (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1))
    {t₀ t₁ t₂ t₃ : (Fin m → M) → ZFSet.{u}}
    (ht₀ : IsDefTerm M m t₀) (ht₁ : IsDefTerm M m t₁)
    (ht₂ : IsDefTerm M m t₂) (ht₃ : IsDefTerm M m t₃) :
    ZFClass.IsDef M m (fun xs ↦ P (t₀ xs) (t₁ xs) (t₂ xs) (t₃ xs)) :=
  (ZFClass.IsDef.ex (ht₀.2.and (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex
    (ht₂.lift.lift.2.and (ZFClass.IsDef.ex (ht₃.lift.lift.lift.2.and
      (hP.relabel ![3, 2, 1, 0]))))))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      vecCons_comp_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₀.1 xs⟩, rfl, ⟨_, ht₁.1 xs⟩, rfl,
        ⟨_, ht₂.1 xs⟩, rfl, ⟨_, ht₃.1 xs⟩, rfl, h⟩,
      fun ⟨_, h₀, _, h₁, _, h₂, _, h₃, hp⟩ ↦ h₀ ▸ h₁ ▸ h₂ ▸ h₃ ▸ hp⟩

private lemma IsDefTerm.eq {m : ℕ} {t₁ t₂ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) :
    ZFClass.IsDef M m (fun xs ↦ t₁ xs = t₂ xs) :=
  isDef_comp2 (P := Eq) (ZFClass.IsDef.of_eq (n := 2) 0 1) ht₁ ht₂

private lemma IsDefTerm.mem {m : ℕ} {t₁ t₂ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) :
    ZFClass.IsDef M m (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  isDef_comp2 (P := fun a b ↦ a ∈ b) (ZFClass.IsDef.of_mem (n := 2) 0 1) ht₁ ht₂

private lemma IsDefTerm.pair (hM : M.IsZFModel) {m : ℕ} {t₁ t₂ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) :
    IsDefTerm M m (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    isDef_comp3 (P := fun a b c ↦ c = ZFSet.pair a b)
      (ZFClass.zfDef_isPair.toIsDef hM) ht₁.lift ht₂.lift (isDefTerm_var 0)⟩

private lemma IsDefTerm.upair (hM : M.IsZFModel) {m : ℕ} {t₁ t₂ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) :
    IsDefTerm M m (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    isDef_comp3 (P := fun a b c ↦ c = ({a, b} : ZFSet.{u}))
      (ZFClass.zfDef_isUpair.toIsDef hM) ht₁.lift ht₂.lift (isDefTerm_var 0)⟩

private lemma IsDefTerm.succ (hM : M.IsZFModel) {m : ℕ} {t : (Fin m → M) → ZFSet.{u}}
    (ht : IsDefTerm M m t) : IsDefTerm M m (fun xs ↦ insert (t xs) (t xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.succ_mem (ht.1 xs),
    isDef_comp3 (P := fun a b c ↦ c = insert a b)
      (ZFClass.zfDef_isInsert.toIsDef hM) ht.lift ht.lift (isDefTerm_var 0)⟩

private lemma IsDefTerm.isFunc (hM : M.IsZFModel) {m : ℕ}
    {t₁ t₂ t₃ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) (ht₃ : IsDefTerm M m t₃) :
    ZFClass.IsDef M m (fun xs ↦ ZFSet.IsFunc (t₁ xs) (t₂ xs) (t₃ xs)) :=
  isDef_comp3 (P := ZFSet.IsFunc) (ZFClass.zfDef_isFunc.toIsDef hM) ht₁ ht₂ ht₃

private lemma IsDefTerm.ball (htr : M.IsTransitiveClass) {m : ℕ}
    {t : (Fin m → M) → ZFSet.{u}} (ht : IsDefTerm M m t)
    {P : (Fin m → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (m + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M m (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((isDefTerm_var 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma IsDefTerm.bex (htr : M.IsTransitiveClass) {m : ℕ}
    {t : (Fin m → M) → ZFSet.{u}} (ht : IsDefTerm M m t)
    {P : (Fin m → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (m + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M m (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((isDefTerm_var 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma sep_mem_of_isDef (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private lemma IsDefTerm.sep (hM : M.IsZFModel) {m : ℕ}
    {t : (Fin m → M) → ZFSet.{u}} (ht : IsDefTerm M m t)
    {P : (Fin m → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (m + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    IsDefTerm M m (fun xs ↦ (t xs).sep (P xs)) :=
  let hmem : ∀ xs, (t xs).sep (P xs) ∈ M := fun xs ↦ hM.sep_mem_param (ht.1 xs) (P := P) hP xs
  ⟨hmem, hM.isTransitiveClass.isDef_eq_of_mem_iff (Q := fun xs z ↦ z ∈ t xs ∧ P xs z)
    hmem (((isDefTerm_var 0).mem ht.lift).and hP) fun _ _ ↦ ZFSet.mem_sep⟩

private lemma IsDefTerm.comp2 {m : ℕ} {f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hf : IsDefTerm M 2 (fun xs ↦ f (xs 0).1 (xs 1).1))
    {t₀ t₁ : (Fin m → M) → ZFSet.{u}} (ht₀ : IsDefTerm M m t₀) (ht₁ : IsDefTerm M m t₁) :
    IsDefTerm M m (fun xs ↦ f (t₀ xs) (t₁ xs)) :=
  ⟨fun xs ↦ hf.1 ![⟨t₀ xs, ht₀.1 xs⟩, ⟨t₁ xs, ht₁.1 xs⟩],
    isDef_comp3 (P := fun a b c ↦ a = f b c) hf.2 (isDefTerm_var 0) ht₀.lift ht₁.lift⟩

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

private lemma isDef_isZFBijection (hM : M.IsZFModel) {m : ℕ}
    {t₁ t₂ t₃ : (Fin m → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M m t₁) (ht₂ : IsDefTerm M m t₂) (ht₃ : IsDefTerm M m t₃) :
    ZFClass.IsDef M m (fun xs ↦ ZFSet.IsZFBijection (t₁ xs) (t₂ xs) (t₃ xs)) := by
  let htr := hM.isTransitiveClass
  have hdInj : ZFClass.IsDef M m (fun xs ↦ ∀ a₁ ∈ t₁ xs, ∀ a₂ ∈ t₁ xs, ∀ b ∈ t₂ xs,
      ZFSet.pair a₁ b ∈ t₃ xs → ZFSet.pair a₂ b ∈ t₃ xs → a₁ = a₂) :=
    ht₁.ball htr <| ht₁.lift.ball htr <| ht₂.lift.lift.ball htr <|
      ((((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
       (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
        (isDefTerm_var 2).eq (isDefTerm_var 1))
  have hdSurj : ZFClass.IsDef M m (fun xs ↦ ∀ b ∈ t₂ xs, ∃ a ∈ t₁ xs, ZFSet.pair a b ∈ t₃ xs) :=
    ht₂.ball htr <| ht₁.lift.bex htr <|
      ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem ht₃.lift.lift
  refine (((ht₁.isFunc hM ht₂ ht₃).and hdInj).and hdSurj).congr fun _ ↦ ?_
  rw [ZFSet.isZFBijection_iff]
  exact ⟨fun ⟨hfn, hinj, hsurj⟩ ↦ ⟨⟨hfn, fun a₁ ha₁ a₂ ha₂ b _ ↦ hinj a₁ ha₁ a₂ ha₂ b⟩, hsurj⟩,
    fun ⟨⟨hfn, hinj⟩, hsurj⟩ ↦ ⟨hfn, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
      hinj a₁ ha₁ a₂ ha₂ b (ZFSet.pair_mem_prod.mp (hfn.1 h₁)).2 h₁ h₂, hsurj⟩⟩

private noncomputable def natZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
private lemma natZF_injective : Function.Injective natZF.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)
private lemma natZF_zero : natZF.{u} 0 = ∅ := by simp [natZF]
private lemma natZF_mem_omega (n : ℕ) : natZF.{u} n ∈ ZFSet.omega.{u} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, natZF, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩
private lemma mem_omega_iff_natZF {z : ZFSet.{u}} :
    z ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, z = natZF n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨_, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩
private lemma insert_natZF (n : ℕ) : insert (natZF.{u} n) (natZF n) = natZF (n + 1) := by
  simp [natZF, Nat.cast_add, Nat.cast_one]
private lemma mem_natZF_iff {m n : ℕ} : natZF.{u} m ∈ natZF.{u} n ↔ m < n := by
  rw [natZF, natZF, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]
private lemma mem_insert_natZF_iff {m n : ℕ} : natZF.{u} m ∈ insert (natZF n) (natZF n) ↔ m ≤ n :=
  by rw [insert_natZF, mem_natZF_iff, Nat.lt_succ_iff]
private lemma mem_omega_of_mem_mem_omega {m k : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hk : k ∈ m) : k ∈ ZFSet.omega.{u} := by
  obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hm
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  rw [ZFSet.omega_eq_toZFSet_omega0]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))

private noncomputable def finEquivNatZF (n : ℕ) : Fin n ≃ ↥(natZF.{u} n) :=
  Equiv.ofBijective (fun i : Fin n ↦ ⟨natZF i.1, mem_natZF_iff.mpr i.2⟩)
    ⟨fun _ _ h ↦ Fin.ext (natZF_injective (congrArg Subtype.val h)),
      fun ⟨_, hz⟩ ↦ let ⟨_, hβ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hz
        let ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
        ⟨⟨k, Nat.cast_lt.mp (hk ▸ hβ)⟩, Subtype.ext (hk ▸ hEq)⟩⟩

private lemma isFunc_fin_range {m : ℕ} {A B : ZFSet.{u}} (e : Fin m ≃ ↥A) (val : Fin m → ↥B) :
    ZFSet.IsFunc A B (ZFSet.range fun i : Fin m ↦ ZFSet.pair (e i).1 (val i).1) ∧
      ∀ i : Fin m, ∀ y,
        ZFSet.pair (e i).1 y ∈ (ZFSet.range fun j : Fin m ↦ ZFSet.pair (e j).1 (val j).1) ↔
          y = (val i).1 := by
  let g : Fin m → ZFSet.{u} := fun i ↦ ZFSet.pair (e i).1 (val i).1
  have hpair_iff : ∀ (i : Fin m) (y : ZFSet.{u}),
      ZFSet.pair (e i).1 y ∈ ZFSet.range g ↔ y = (val i).1 := fun i y ↦
    ⟨fun hy ↦ let ⟨j, hj⟩ := ZFSet.mem_range.mp hy; let ⟨hji, hv⟩ := ZFSet.pair_injective hj
      hv.symm.trans (congrArg (fun idx ↦ (val idx).1) (e.injective (Subtype.ext hji))),
      fun hy ↦ hy ▸ ZFSet.mem_range.mpr ⟨i, rfl⟩⟩
  refine ⟨⟨fun p hp ↦ let ⟨i, hi⟩ := ZFSet.mem_range.mp hp
      hi ▸ ZFSet.pair_mem_prod.mpr ⟨(e i).2, (val i).2⟩, fun a ha ↦ ?_⟩, hpair_iff⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩; have haEq : (e i).1 = a := congrArg Subtype.val hi
  exact ⟨(val i).1, haEq ▸ (hpair_iff i _).mpr rfl,
    fun y hy ↦ (hpair_iff i y).mp (haEq.symm ▸ hy)⟩

private lemma isFunc_seq_natZF {m : ℕ} {V : ZFSet.{u}} (x : Fin (m + 1) → ↥V) :
    ∃ s, ZFSet.IsFunc (insert (natZF m) (natZF m)) V s ∧
      ∀ i : Fin (m + 1), ∀ y, ZFSet.pair (natZF i.1) y ∈ s ↔ y = (x i).1 := by
  obtain ⟨hfn, hiff⟩ := isFunc_fin_range (finEquivNatZF.{u} (m + 1)) x
  rw [insert_natZF m]; exact ⟨_, hfn, fun i y ↦ hiff i y⟩

private lemma func_fin_mem_of_mem (hM : M.IsZFModel) {m : ℕ} {U s : ZFSet.{u}}
    (hUM : U ∈ M) (hs : ZFSet.IsFunc (natZF m) U s) : s ∈ M := by
  let e := finEquivNatZF.{u} m; let val : Fin m → ↥U := fun i ↦ zfFuncToMap hs (e i)
  have hsEq : s = ZFSet.range fun i : Fin m ↦ ZFSet.pair (e i).1 (val i).1 := by
    ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hs.1 hp)
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩; have haEq : (e i).1 = a := congrArg Subtype.val hi
      have hbEq : (val i).1 = b :=
        congrArg Subtype.val ((zfFuncToMap_eq_iff hs (e i) ⟨b, hb⟩).mpr (haEq.symm ▸ hp))
      exact ZFSet.mem_range.mpr ⟨i, by rw [haEq, hbEq]⟩
    · obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp; exact pair_zfFuncToMap_mem hs (e i)
  rw [hsEq]
  exact hM.isRudimentaryClosed.range_fin_mem fun i ↦ hM.isRudimentaryClosed.pair_mem
    (hM.isRudimentaryClosed.natCast_toZFSet_mem i.1)
    (hM.isTransitiveClass.mem_of_mem hUM (val i).2)

private lemma func_omega_mem_of_mem (hM : M.IsZFModel) {U k s : ZFSet.{u}}
    (hUM : U ∈ M) (hkω : k ∈ ZFSet.omega.{u}) (hs : ZFSet.IsFunc (insert k k) U s) : s ∈ M := by
  obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hkω
  exact func_fin_mem_of_mem hM hUM (insert_natZF m ▸ hs)

/-! ### 1. BFS Distance Layers and Graph Countability in `M` -/

/-- `u` and `v` are joined by a walk of length `k ∈ ω` in `(V, E)`. -/
def HasZFWalkLen (V E k u v : ZFSet.{u}) : Prop :=
  ∃ s, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
    ∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E

theorem hasZFWalkLen_def (V E k u v : ZFSet.{u}) : HasZFWalkLen V E k u v =
    (∃ s, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
      ∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
        ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E) := by rfl

@[grind =] theorem hasZFWalkLen_iff : HasZFWalkLen V E k u v ↔
    ∃ s, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
      ∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
        ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E := by rfl

/-- BFS distance layer at distance `n` from root `r` in `(V, E)`. -/
def bfsLayer (V E r n : ZFSet.{u}) : ZFSet.{u} :=
  V.sep (fun v ↦ HasZFWalkLen V E n r v ∧ ∀ m ∈ n, ¬ HasZFWalkLen V E m r v)

theorem bfsLayer_def (V E r n : ZFSet.{u}) : bfsLayer V E r n =
    V.sep (fun v ↦ HasZFWalkLen V E n r v ∧ ∀ m ∈ n, ¬ HasZFWalkLen V E m r v) := by rfl

@[simp, grind =] theorem mem_bfsLayer_iff {v : ZFSet.{u}} : v ∈ bfsLayer V E r n ↔
    v ∈ V ∧ HasZFWalkLen V E n r v ∧ ∀ m ∈ n, ¬ HasZFWalkLen V E m r v := by
  rw [bfsLayer_def, ZFSet.mem_sep]

theorem bfsLayer_subset : bfsLayer V E r n ⊆ V := by rw [bfsLayer_def]; exact ZFSet.sep_subset

private def HasZFWalkLenM (M : ZFClass.{u}) (V E k u v : ZFSet.{u}) : Prop :=
  ∃ s ∈ M, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
    ∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E

private lemma hasZFWalkLen_iff_hasZFWalkLenM (hM : M.IsZFModel) (hVM : V ∈ M)
    (hkω : k ∈ ZFSet.omega.{u}) : HasZFWalkLen V E k u v ↔ HasZFWalkLenM M V E k u v :=
  ⟨fun ⟨s, hfn, h0, hk, hstep⟩ ↦
      ⟨s, func_omega_mem_of_mem hM hVM hkω hfn, hfn, h0, hk, hstep⟩,
    fun ⟨s, _, hfn, h0, hk, hstep⟩ ↦ ⟨s, hfn, h0, hk, hstep⟩⟩

private lemma isDef_hasZFWalkLenM (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M) :
    ZFClass.IsDef M 3 (fun xs ↦ HasZFWalkLenM M V E (xs 0).1 (xs 1).1 (xs 2).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Q : (Fin 4 → M) → Prop := fun xs ↦
    ZFSet.IsFunc (insert (xs 1).1 (xs 1).1) V (xs 0).1 ∧
    ZFSet.pair ∅ (xs 2).1 ∈ (xs 0).1 ∧ ZFSet.pair (xs 1).1 (xs 3).1 ∈ (xs 0).1 ∧
    ∀ m ∈ (xs 1).1, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ (xs 0).1 → ZFSet.pair (insert m m) b ∈ (xs 0).1 →
        ({a, b} : ZFSet.{u}) ∈ E
  have hQ : ZFClass.IsDef M 4 Q :=
    (((isDefTerm_var 1).succ hM).isFunc hM (isDefTerm_const hVM) (isDefTerm_var 0)).and <|
    (((isDefTerm_const hrud.empty_mem).pair hM (isDefTerm_var 2)).mem (isDefTerm_var 0)).and <|
    (((isDefTerm_var 1).pair hM (isDefTerm_var 3)).mem (isDefTerm_var 0)).and <|
    (isDefTerm_var 1).ball htr <| (isDefTerm_const hVM).ball htr <|
      (isDefTerm_const hVM).ball htr <|
        ((((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 3)).imp <|
         ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 3)).imp <|
          ((isDefTerm_var 1).upair hM (isDefTerm_var 0)).mem (isDefTerm_const hEM))
  exact (ZFClass.IsDef.ex hQ).congr fun _ ↦
    ⟨fun ⟨s, hsM, hs⟩ ↦ ⟨⟨s, hsM⟩, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, hs⟩⟩

theorem bfsLayer_mem (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hrM : r ∈ M) (hnω : n ∈ ZFSet.omega.{u}) : bfsLayer V E r n ∈ M := by
  let htr := hM.isTransitiveClass
  have hnM := hM.isRudimentaryClosed.mem_of_mem_omega hnω
  have hwalk := isDef_hasZFWalkLenM hM hVM hEM
  have hdefLayer : ZFClass.IsDef M 1 (fun xs ↦
      HasZFWalkLenM M V E n r (xs 0).1 ∧ ∀ m ∈ n, ¬ HasZFWalkLenM M V E m r (xs 0).1) :=
    (isDef_comp3 hwalk (isDefTerm_const hnM) (isDefTerm_const hrM) (isDefTerm_var 0)).and <|
      (isDefTerm_const hnM).ball htr <|
        (isDef_comp3 hwalk (isDefTerm_var 0) (isDefTerm_const hrM) (isDefTerm_var 1)).not
  have hEq : bfsLayer V E r n = V.sep (fun v ↦
      HasZFWalkLenM M V E n r v ∧ ∀ m ∈ n, ¬ HasZFWalkLenM M V E m r v) := by
    ext v; rw [mem_bfsLayer_iff, ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ and_congr (hasZFWalkLen_iff_hasZFWalkLenM hM hVM hnω) ?_
    exact forall₂_congr fun m hm ↦ not_congr
      (hasZFWalkLen_iff_hasZFWalkLenM hM hVM (mem_omega_of_mem_mem_omega hnω hm))
  rw [hEq]; exact sep_mem_of_isDef hM hVM hdefLayer

theorem bfsLayer_disjoint {m n : ℕ} (hmn : m ≠ n) :
    bfsLayer V E r (m : Ordinal.{u}).toZFSet ∩
      bfsLayer V E r (n : Ordinal.{u}).toZFSet = ∅ := by
  ext v; simp only [ZFSet.mem_inter, mem_bfsLayer_iff, ZFSet.notMem_empty, iff_false]
  rintro ⟨⟨_, hm, hmmin⟩, ⟨_, hn, hnmin⟩⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hnmin _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)) hm
  · exact hmn rfl
  · exact hmmin _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hgt)) hn

private lemma singleton_notMem_of_isZFGraph (hG : IsZFGraph V E) (x : ZFSet.{u}) :
    ({x, x} : ZFSet.{u}) ∉ E := fun hx ↦ by
  obtain ⟨a, _, b, _, hab, heq⟩ := (isZFGraph_iff.mp hG) _ hx
  have h1 : a = x := by simpa using ZFSet.ext_iff.mp heq.symm a
  have h2 : b = x := by simpa using ZFSet.ext_iff.mp heq.symm b
  exact hab (h1.trans h2.symm)

private lemma exists_walk_of_seq (hG : IsZFGraph V E) :
    ∀ {m : ℕ} (x : Fin (m + 1) → ↥V),
      (∀ j : Fin m, ({(x j.castSucc).1, (x j.succ).1} : ZFSet.{u}) ∈ E) →
      ∃ p : (zfSimpleGraph V E).Walk (x 0) (x (Fin.last m)), p.length = m
  | 0, _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | m + 1, x, hadj => by
    obtain ⟨p, hp⟩ := exists_walk_of_seq hG (fun j : Fin (m + 1) ↦ x j.castSucc)
      (fun j : Fin m ↦ by simpa [Fin.castSucc_succ] using hadj j.castSucc)
    have hne : x (Fin.last m).castSucc ≠ x (Fin.last (m + 1)) := fun h ↦ by
      have he := hadj (Fin.last m)
      have hval : (x (Fin.last m).castSucc).1 = (x (Fin.last m).succ).1 := by
        simpa [Fin.succ_last] using congrArg Subtype.val h
      exact singleton_notMem_of_isZFGraph hG _ (hval ▸ he)
    have hadjLast : (zfSimpleGraph V E).Adj (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) :=
      zfSimpleGraph_adj.mpr ⟨hne, by simpa [Fin.succ_last] using hadj (Fin.last m)⟩
    exact ⟨(p.concat hadjLast).copy (congrArg x (Fin.ext rfl)) rfl, by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_concat, hp]⟩

private lemma walk_of_hasZFWalkLen (hG : IsZFGraph V E) {m : ℕ} {u₀ v₀ : ↥V}
    (hw : HasZFWalkLen V E (natZF m) u₀.1 v₀.1) :
    ∃ p : (zfSimpleGraph V E).Walk u₀ v₀, p.length = m := by
  obtain ⟨s, hsfn, h0, hm, hstep⟩ := hasZFWalkLen_iff.mp hw
  have hmem : ∀ i : Fin (m + 1), natZF i.1 ∈ insert (natZF m) (natZF m) :=
    fun i ↦ mem_insert_natZF_iff.mpr (Nat.lt_succ_iff.mp i.2)
  let x : Fin (m + 1) → ↥V := fun i ↦ zfFuncToMap hsfn ⟨natZF i.1, hmem i⟩
  obtain ⟨p, hp⟩ := exists_walk_of_seq hG x fun j ↦ hstep (natZF j.1) (mem_natZF_iff.mpr j.2)
    (x j.castSucc).1 (x j.castSucc).2 (x j.succ).1 (x j.succ).2
    (pair_zfFuncToMap_mem hsfn _)
    (insert_natZF j.1 ▸ pair_zfFuncToMap_mem hsfn ⟨natZF (j.1 + 1), hmem j.succ⟩)
  have h0' : ZFSet.pair (natZF (0 : Fin (m + 1)).1) u₀.1 ∈ s := by
    rw [Fin.val_zero, natZF_zero]; exact h0
  have hm' : ZFSet.pair (natZF (Fin.last m).1) v₀.1 ∈ s := hm
  exact ⟨p.copy ((zfFuncToMap_eq_iff hsfn ⟨natZF (0 : Fin (m + 1)).1, hmem 0⟩ u₀).mpr h0')
    ((zfFuncToMap_eq_iff hsfn ⟨natZF (Fin.last m).1, hmem (Fin.last m)⟩ v₀).mpr hm'),
    (SimpleGraph.Walk.length_copy _ _ _).trans hp⟩

private lemma hasZFWalkLen_of_walk_prefix {u₀ v₀ : ↥V}
    (p : (zfSimpleGraph V E).Walk u₀ v₀) {m : ℕ} (hm : m ≤ p.length) :
    HasZFWalkLen V E (natZF m) u₀.1 (p.getVert m).1 := by
  obtain ⟨s, hfn, hiff⟩ := isFunc_seq_natZF (fun i : Fin (m + 1) ↦ p.getVert i.1)
  refine hasZFWalkLen_iff.mpr ⟨s, hfn,
    natZF_zero ▸ (hiff 0 _).mpr (congrArg Subtype.val p.getVert_zero).symm,
    (hiff ⟨m, Nat.lt_succ_self m⟩ _).mpr rfl, fun k hk a _ b _ hka hkb ↦ ?_⟩
  obtain ⟨j, hj⟩ := (finEquivNatZF m).surjective ⟨k, hk⟩
  have hjEq : natZF j.1 = k := congrArg Subtype.val hj
  rw [(hiff ⟨j.1, Nat.lt_succ_of_lt j.2⟩ a).mp (hjEq ▸ hka),
    (hiff ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ b).mp (insert_natZF j.1 ▸ hjEq ▸ hkb)]
  exact (zfSimpleGraph_adj.mp (p.adj_getVert_succ (lt_of_lt_of_le j.2 hm))).2

private lemma hasZFWalkLen_of_walk {u₀ v₀ : ↥V} (p : (zfSimpleGraph V E).Walk u₀ v₀) :
    HasZFWalkLen V E (natZF p.length) u₀.1 v₀.1 :=
  by simpa [p.getVert_length] using hasZFWalkLen_of_walk_prefix p le_rfl

private lemma bfsLayer_step_pred (hG : IsZFGraph V E) {r₀ : ↥V} {k : ℕ}
    {v : ↥(bfsLayer V E r₀.1 (natZF (k + 1)))} :
    ∃ u : ↥(bfsLayer V E r₀.1 (natZF k)),
      (zfSimpleGraph V E).Adj ⟨u.1, bfsLayer_subset u.2⟩ ⟨v.1, bfsLayer_subset v.2⟩ := by
  obtain ⟨hvV, hwalk, hmin⟩ := mem_bfsLayer_iff.mp v.2
  obtain ⟨p, hp⟩ := walk_of_hasZFWalkLen hG (u₀ := r₀) (v₀ := ⟨v.1, hvV⟩) hwalk
  let u := p.getVert k
  have hadj : (zfSimpleGraph V E).Adj u ⟨v.1, hvV⟩ := by
    have h := p.adj_getVert_succ (by omega : k < p.length)
    have hkv : p.getVert (k + 1) = ⟨v.1, hvV⟩ :=
      (congrArg p.getVert hp.symm).trans p.getVert_length
    rwa [hkv] at h
  have huMin : ∀ m ∈ natZF.{u} k, ¬ HasZFWalkLen V E m r₀.1 u.1 := fun m hm hum ↦ by
    obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp
      (mem_omega_of_mem_mem_omega (natZF_mem_omega k) hm)
    obtain ⟨q, hq⟩ := walk_of_hasZFWalkLen hG (u₀ := r₀) (v₀ := u) hum
    exact hmin (natZF (j + 1)) (mem_natZF_iff.mpr (Nat.succ_lt_succ (mem_natZF_iff.mp hm)))
      (by simpa [hq] using hasZFWalkLen_of_walk (q.concat hadj))
  exact ⟨⟨u.1, mem_bfsLayer_iff.mpr ⟨u.2, hasZFWalkLen_of_walk_prefix p (by omega), huMin⟩⟩, hadj⟩

private lemma bfsLayer_natZF_finite (hG : IsZFGraph V E) (hlf : IsZFLocallyFinite V E)
    (hr : r ∈ V) : ∀ k : ℕ, Finite ↥(bfsLayer V E r (natZF k))
  | 0 => @Finite.of_subsingleton _ ⟨fun v₁ v₂ ↦ by
      obtain ⟨_, hw₁, _⟩ := mem_bfsLayer_iff.mp v₁.2
      obtain ⟨_, hw₂, _⟩ := mem_bfsLayer_iff.mp v₂.2
      obtain ⟨p₁, hp₁⟩ := walk_of_hasZFWalkLen hG (u₀ := ⟨r, hr⟩)
        (v₀ := ⟨v₁.1, bfsLayer_subset v₁.2⟩) hw₁
      obtain ⟨p₂, hp₂⟩ := walk_of_hasZFWalkLen hG (u₀ := ⟨r, hr⟩)
        (v₀ := ⟨v₂.1, bfsLayer_subset v₂.2⟩) hw₂
      exact Subtype.ext ((congrArg Subtype.val (p₁.eq_of_length_eq_zero hp₁).symm).trans
        (congrArg Subtype.val (p₂.eq_of_length_eq_zero hp₂)))⟩
  | k + 1 => by
    have _ := bfsLayer_natZF_finite hG hlf hr k
    have _ : ∀ u : ↥(bfsLayer V E r (natZF k)),
        Finite ↥((zfSimpleGraph V E).neighborSet ⟨u.1, bfsLayer_subset u.2⟩) :=
      fun u ↦ (isZFLocallyFinite_iff.mp hlf ⟨u.1, bfsLayer_subset u.2⟩).to_subtype
    let toSig : ↥(bfsLayer V E r (natZF (k + 1))) →
        Σ u : ↥(bfsLayer V E r (natZF k)),
          ↥((zfSimpleGraph V E).neighborSet ⟨u.1, bfsLayer_subset u.2⟩) := fun v ↦
      let hex := bfsLayer_step_pred hG (r₀ := ⟨r, hr⟩) (k := k) (v := v)
      ⟨Classical.choose hex, ⟨⟨v.1, bfsLayer_subset v.2⟩, Classical.choose_spec hex⟩⟩
    exact Finite.of_injective toSig fun v₁ v₂ h ↦ Subtype.ext <| congrArg
      (fun q : Σ u : ↥(bfsLayer V E r (natZF k)),
        ↥((zfSimpleGraph V E).neighborSet ⟨u.1, bfsLayer_subset u.2⟩) ↦ q.2.1.1) h

theorem bfsLayer_finite (hG : IsZFGraph V E) (hlf : IsZFLocallyFinite V E)
    (hr : r ∈ V) (k : ℕ) : Finite ↥(bfsLayer V E r (k : Ordinal.{u}).toZFSet) :=
  bfsLayer_natZF_finite hG hlf hr k

theorem mem_sUnion_bfsLayer_of_isZFConnected (hconn : IsZFConnected V E)
    (hr : r ∈ V) (hv : v ∈ V) :
    ∃ k : ℕ, v ∈ bfsLayer V E r (k : Ordinal.{u}).toZFSet := by
  classical
  obtain ⟨p⟩ := (isZFConnected_iff.mp hconn) ⟨r, hr⟩ ⟨v, hv⟩
  have hex : ∃ m : ℕ, HasZFWalkLen V E (natZF m) r v := ⟨p.length, hasZFWalkLen_of_walk p⟩
  refine ⟨Nat.find hex, mem_bfsLayer_iff.mpr ⟨hv, Nat.find_spec hex, fun m hm ↦ ?_⟩⟩
  obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp
    (mem_omega_of_mem_mem_omega (natZF_mem_omega (Nat.find hex)) hm)
  exact Nat.find_min hex (mem_natZF_iff.mp hm)

theorem bfsLayer_nonempty_of_isZFInfinite (hG : IsZFGraph V E) (hinf : IsZFInfinite V)
    (hlf : IsZFLocallyFinite V E) (hconn : IsZFConnected V E) (hr : r ∈ V) (k : ℕ) :
    (bfsLayer V E r (k : Ordinal.{u}).toZFSet).Nonempty := by
  by_contra hne
  have hempty_ge : ∀ d : ℕ, ∀ v, v ∉ bfsLayer V E r (natZF (k + d)) := fun d ↦ by
    induction d with
    | zero => exact fun v hv ↦ hne ⟨v, hv⟩
    | succ d ih =>
      intro v hv
      obtain ⟨u, _⟩ := bfsLayer_step_pred hG (r₀ := ⟨r, hr⟩) (k := k + d) (v := ⟨v, hv⟩)
      exact ih u.1 u.2
  let toFin : ↥V → Σ i : Fin k, ↥(bfsLayer V E r (natZF i.1)) := fun v ↦
    let hex := mem_sUnion_bfsLayer_of_isZFConnected hconn hr v.2
    have hm_lt : Classical.choose hex < k := by
      by_contra! hge
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      exact hempty_ge d v.1 (hd ▸ Classical.choose_spec hex)
    ⟨⟨Classical.choose hex, hm_lt⟩, ⟨v.1, Classical.choose_spec hex⟩⟩
  have _ : ∀ i : Fin k, Finite ↥(bfsLayer V E r (natZF i.1)) :=
    fun i ↦ bfsLayer_finite hG hlf hr i.1
  exact (isZFInfinite_iff.mp hinf).not_finite
    (Finite.of_injective toFin fun v₁ v₂ h ↦ Subtype.ext (congrArg (fun q ↦ q.2.1) h))

/-- Under $\mathsf{AC}_{\mathrm{fin}}^\omega$, any infinite locally finite connected graph in `M`
is countably infinite and well-orderable in `M`. -/
theorem infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
    (hM : M.IsZFModel) (hac : SatisfiesCountableACFin M) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hinf : IsZFInfinite V) (hlf : IsZFLocallyFinite V E)
    (hconn : IsZFConnected V E) :
    Equipotent M ZFSet.omega.{u} V ∧ IsZFWellOrderable M V := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨r₀⟩ := (isZFConnected_iff.mp hconn).nonempty; have hr₀M := htr.mem_of_mem hVM r₀.2
  let P := V.powerset.sep (· ∈ M); have hPM : P ∈ M := hM.satisfiesPowerset V hVM
  let layerTerm : (Fin 1 → M) → ZFSet.{u} := fun xs ↦
    V.sep (fun v ↦ HasZFWalkLenM M V E (xs 0).1 r₀.1 v ∧
      ∀ m ∈ (xs 0).1, ¬ HasZFWalkLenM M V E m r₀.1 v)
  have hwalk := isDef_hasZFWalkLenM hM hVM hEM
  have hdefLayer : IsDefTerm M 1 layerTerm := (isDefTerm_const hVM).sep hM <|
    (isDef_comp3 hwalk (isDefTerm_var 1) (isDefTerm_const hr₀M) (isDefTerm_var 0)).and <|
      (isDefTerm_var 1).ball htr <|
        (isDef_comp3 hwalk (isDefTerm_var 0) (isDefTerm_const hr₀M) (isDefTerm_var 1)).not
  obtain ⟨fam, hfamM, hfamFn, hfam_iff⟩ := exists_func_of_isDefTerm hM hrud.omega_mem hPM
    hdefLayer fun _ _ ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hdefLayer.1 _⟩
  have hfam_val : ∀ {m A}, m ∈ ZFSet.omega → ZFSet.pair m A ∈ fam →
      A = bfsLayer V E r₀.1 m := fun {m A} hmω hmA ↦ by
    rw [(hfam_iff ⟨m, hrud.mem_of_mem_omega hmω⟩ hmω A).mp hmA]
    ext v; rw [ZFSet.mem_sep, mem_bfsLayer_iff]
    exact and_congr_right fun _ ↦ and_congr (hasZFWalkLen_iff_hasZFWalkLenM hM hVM hmω).symm
      (forall₂_congr fun k hk ↦ not_congr
        (hasZFWalkLen_iff_hasZFWalkLenM hM hVM (mem_omega_of_mem_mem_omega hmω hk)).symm)
  have hRngM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hsUnionEq : (zfRange fam).sUnion = V := ZFSet.ext fun z ↦
    ⟨fun hz ↦ let ⟨_, hAR, hzA⟩ := ZFSet.mem_sUnion.mp hz
      ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp (zfRange_subset_of_isFunc hfamFn hAR)).1 hzA,
     fun hz ↦ let ⟨k, hkz⟩ := mem_sUnion_bfsLayer_of_isZFConnected hconn r₀.2 hz
      let ⟨_, hkA, _⟩ := hfamFn.2 (natZF k) (natZF_mem_omega k)
      ZFSet.mem_sUnion.mpr ⟨_, mem_zfRange.mpr
        ⟨natZF k, (hfam_val (natZF_mem_omega k) hkA) ▸ hkA⟩, hkz⟩⟩
  have hneFam : ∀ m ∈ ZFSet.omega, ∀ A, ZFSet.pair m A ∈ fam → A ≠ ∅ := fun m hmω A hmA h0 ↦
    let ⟨k, hk⟩ := mem_omega_iff_natZF.mp hmω
    let ⟨v, hv⟩ := bfsLayer_nonempty_of_isZFInfinite hG hinf hlf hconn r₀.2 k
    ZFSet.notMem_empty v ((hk ▸ (hfam_val hmω hmA ▸ h0)) ▸ hv)
  have hfinFam : ∀ m ∈ ZFSet.omega, ∀ A, ZFSet.pair m A ∈ fam → Finite ↥A := fun m hmω A hmA ↦ by
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hmω
    rw [hfam_val hmω hmA]; exact bfsLayer_finite hG hlf r₀.2 k
  have hdisjFam : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B, ZFSet.pair i A ∈ fam →
      ZFSet.pair j B ∈ fam → A ∩ B = ∅ := fun i hiω j hjω hij A B hiA hjB ↦ by
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hiω; obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hjω
    rw [hfam_val hiω hiA, hfam_val hjω hjB]
    exact bfsLayer_disjoint fun h ↦ hij (congrArg natZF h)
  have hbijFam : ZFSet.IsZFBijection ZFSet.omega (zfRange fam) fam := by
    refine ⟨isFunc_zfRange_of_isFunc hfamFn, fun i₁ hi₁ i₂ hi₂ A h₁ h₂ ↦ ?_, fun A hA ↦
      let ⟨m, hmA⟩ := mem_zfRange.mp hA; ⟨m, (ZFSet.pair_mem_prod.mp (hfamFn.1 hmA)).1, hmA⟩⟩
    by_contra hne_idx
    have hii : A ∩ A = A := by ext z; simp
    exact hneFam i₁ hi₁ A h₁ (hii ▸ hdisjFam i₁ hi₁ i₂ hi₂ hne_idx A A h₁ h₂)
  have hleRng : CardLE M (zfRange fam) ZFSet.omega :=
    ((equipotent_iff.mpr ⟨fam, hfamM, hbijFam⟩).symm hM hrud.omega_mem hRngM).cardLE
  have hleV : CardLE M V ZFSet.omega := by
    have huf := (satisfiesCountableACFin_iff_countableUnionFinite hM).mp hac
    rw [← hsUnionEq]
    refine (satisfiesCountableUnionFinite_iff.mp huf) (zfRange fam) hRngM hleRng fun A hA ↦
      let ⟨m, hmA⟩ := mem_zfRange.mp hA
      hfinFam m (ZFSet.pair_mem_prod.mp (hfamFn.1 hmA)).1 A hmA
  have hleOmega : CardLE M ZFSet.omega V := by
    obtain ⟨g, hgM, hgFn, hgmem⟩ :=
      (satisfiesCountableACFin_iff_forall_disjoint_omega_family hM).mp hac
        P fam hfamM hfamFn hneFam hfinFam hdisjFam
    refine cardLE_iff.mpr ⟨g, hgM, hsUnionEq ▸ hgFn, fun i₁ hi₁ i₂ hi₂ y h₁ h₂ ↦ ?_⟩
    by_contra hij
    obtain ⟨A₁, hi₁A, _⟩ := hfamFn.2 i₁ hi₁; obtain ⟨A₂, hi₂A, _⟩ := hfamFn.2 i₂ hi₂
    exact ZFSet.notMem_empty y ((hdisjFam i₁ hi₁ i₂ hi₂ hij A₁ A₂ hi₁A hi₂A) ▸
      ZFSet.mem_inter.mpr ⟨hgmem i₁ hi₁ A₁ y hi₁A h₁, hgmem i₂ hi₂ A₂ y hi₂A h₂⟩)
  have heqv : Equipotent M ZFSet.omega.{u} V :=
    (equipotent_iff_cardLE_and_cardLE hM hrud.omega_mem hVM).mpr ⟨hleOmega, hleV⟩
  exact ⟨heqv, isZFWellOrderable_iff.mpr
    ⟨Ordinal.omega0, hM.omega0_toZFSet_mem, ZFSet.omega_eq_toZFSet_omega0 ▸ heqv⟩⟩

/-! ### 2. $\mathsf{AC}_{\mathrm{fin}}^\omega$ Implies König's Lemma -/

private def HasZFAvoidWalk (V E S k u v : ZFSet.{u}) : Prop :=
  ∃ s, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
    (∀ j ∈ insert k k, ∀ z ∈ V, ZFSet.pair j z ∈ s → z ∉ S) ∧
    (∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E)

private def HasZFAvoidWalkM (M : ZFClass.{u}) (V E S k u v : ZFSet.{u}) : Prop :=
  ∃ s ∈ M, ZFSet.IsFunc (insert k k) V s ∧ ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
    (∀ j ∈ insert k k, ∀ z ∈ V, ZFSet.pair j z ∈ s → z ∉ S) ∧
    (∀ m ∈ k, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s → ({a, b} : ZFSet.{u}) ∈ E)

private lemma hasZFAvoidWalk_iff_hasZFAvoidWalkM (hM : M.IsZFModel) (hVM : V ∈ M)
    {S : ZFSet.{u}} (hkω : k ∈ ZFSet.omega.{u}) :
    HasZFAvoidWalk V E S k u v ↔ HasZFAvoidWalkM M V E S k u v :=
  ⟨fun ⟨s, hfn, h0, hk, hav, hstep⟩ ↦
      ⟨s, func_omega_mem_of_mem hM hVM hkω hfn, hfn, h0, hk, hav, hstep⟩,
    fun ⟨s, _, hfn, h0, hk, hav, hstep⟩ ↦ ⟨s, hfn, h0, hk, hav, hstep⟩⟩

private lemma isDef_hasZFAvoidWalkM (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M) :
    ZFClass.IsDef M 4
      (fun xs ↦ HasZFAvoidWalkM M V E (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Q : (Fin 5 → M) → Prop := fun xs ↦
    ZFSet.IsFunc (insert (xs 2).1 (xs 2).1) V (xs 0).1 ∧
    ZFSet.pair ∅ (xs 3).1 ∈ (xs 0).1 ∧ ZFSet.pair (xs 2).1 (xs 4).1 ∈ (xs 0).1 ∧
    (∀ j ∈ insert (xs 2).1 (xs 2).1, ∀ z ∈ V, ZFSet.pair j z ∈ (xs 0).1 → z ∉ (xs 1).1) ∧
    (∀ m ∈ (xs 2).1, ∀ a ∈ V, ∀ b ∈ V,
      ZFSet.pair m a ∈ (xs 0).1 → ZFSet.pair (insert m m) b ∈ (xs 0).1 →
        ({a, b} : ZFSet.{u}) ∈ E)
  have hQ : ZFClass.IsDef M 5 Q :=
    (((isDefTerm_var 2).succ hM).isFunc hM (isDefTerm_const hVM) (isDefTerm_var 0)).and <|
    (((isDefTerm_const hrud.empty_mem).pair hM (isDefTerm_var 3)).mem (isDefTerm_var 0)).and <|
    (((isDefTerm_var 2).pair hM (isDefTerm_var 4)).mem (isDefTerm_var 0)).and <|
    ((((isDefTerm_var 2).succ hM).ball htr <| (isDefTerm_const hVM).ball htr <|
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 2)).imp <|
        ((isDefTerm_var 0).mem (isDefTerm_var 3)).not).and <|
    ((isDefTerm_var 2).ball htr <| (isDefTerm_const hVM).ball htr <|
      (isDefTerm_const hVM).ball htr <|
        ((((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 3)).imp <|
         ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 3)).imp <|
          ((isDefTerm_var 1).upair hM (isDefTerm_var 0)).mem (isDefTerm_const hEM))))
  exact (ZFClass.IsDef.ex hQ).congr fun _ ↦
    ⟨fun ⟨s, hsM, hs⟩ ↦ ⟨⟨s, hsM⟩, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, hs⟩⟩

private def CompAvoid (V E S v : ZFSet.{u}) : ZFSet.{u} :=
  V.sep (fun w ↦ ∃ k ∈ ZFSet.omega.{u}, HasZFAvoidWalk V E S k v w)

private def InfCompAvoid (M : ZFClass.{u}) (V E S v : ZFSet.{u}) : Prop :=
  ¬ ∃ m ∈ ZFSet.omega.{u}, ∃ f : M, ZFSet.IsZFBijection m (CompAvoid V E S v) f.1

private lemma infCompAvoid_iff_not_finite (hM : M.IsZFModel)
    {S v : ZFSet.{u}} (hCompM : CompAvoid V E S v ∈ M) :
    InfCompAvoid M V E S v ↔ ¬ Finite ↥(CompAvoid V E S v) := by
  rw [← isZFFinite_iff_finite hM hCompM, isZFFinite_iff]
  refine not_congr ⟨fun ⟨m, hmω, f, hf⟩ ↦ ?_, fun ⟨m, heqv⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hmω
    exact ⟨k, equipotent_iff.mpr ⟨f.1, f.2, hf⟩⟩
  · obtain ⟨f, hfM, hf⟩ := equipotent_iff.mp heqv
    exact ⟨natZF m, natZF_mem_omega m, ⟨f, hfM⟩, hf⟩

private lemma hasZFAvoidWalk_iff_exists_seq {S : ZFSet.{u}} {m : ℕ} {u₀ v₀ : ↥V} :
    HasZFAvoidWalk V E S (natZF m) u₀.1 v₀.1 ↔
      ∃ x : Fin (m + 1) → ↥V, x 0 = u₀ ∧ x (Fin.last m) = v₀ ∧
        (∀ i : Fin (m + 1), (x i).1 ∉ S) ∧
        ∀ j : Fin m, ({(x j.castSucc).1, (x j.succ).1} : ZFSet.{u}) ∈ E := by
  refine ⟨fun ⟨s, hsfn, h0, hm, hav, hstep⟩ ↦ ?_, fun ⟨x, hx0, hxm, hav, hstep⟩ ↦ ?_⟩
  · have hmem : ∀ i : Fin (m + 1), natZF i.1 ∈ insert (natZF m) (natZF m) :=
      fun i ↦ mem_insert_natZF_iff.mpr (Nat.lt_succ_iff.mp i.2)
    let x : Fin (m + 1) → ↥V := fun i ↦ zfFuncToMap hsfn ⟨natZF i.1, hmem i⟩
    have h0' : ZFSet.pair (natZF 0) u₀.1 ∈ s := by rw [natZF_zero]; exact h0
    refine ⟨x, (zfFuncToMap_eq_iff hsfn ⟨natZF 0, hmem 0⟩ u₀).mpr h0',
      (zfFuncToMap_eq_iff hsfn ⟨natZF m, hmem (Fin.last m)⟩ v₀).mpr hm,
      fun i ↦ hav (natZF i.1) (hmem i) (x i).1 (x i).2 (pair_zfFuncToMap_mem hsfn _),
      fun j ↦ hstep (natZF j.1) (mem_natZF_iff.mpr j.2) (x j.castSucc).1 (x j.castSucc).2
        (x j.succ).1 (x j.succ).2 (pair_zfFuncToMap_mem hsfn _)
        (insert_natZF j.1 ▸ pair_zfFuncToMap_mem hsfn ⟨natZF (j.1 + 1), hmem j.succ⟩)⟩
  · obtain ⟨s, hfn, hiff⟩ := isFunc_seq_natZF x
    refine ⟨s, hfn, natZF_zero ▸ (hiff 0 _).mpr (congrArg Subtype.val hx0).symm,
      (hiff (Fin.last m) _).mpr (congrArg Subtype.val hxm).symm,
      fun j hj z _ hjz ↦ ?_, fun k hk a _ b _ hka hkb ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (finEquivNatZF (m + 1)).surjective ⟨j, insert_natZF m ▸ hj⟩
      have hiEq : natZF i.1 = j := congrArg Subtype.val hi
      rw [(hiff i z).mp (hiEq ▸ hjz)]; exact hav i
    · obtain ⟨i, hi⟩ := (finEquivNatZF m).surjective ⟨k, hk⟩
      have hiEq : natZF i.1 = k := congrArg Subtype.val hi
      rw [(hiff ⟨i.1, Nat.lt_succ_of_lt i.2⟩ a).mp (hiEq ▸ hka),
        (hiff ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).mp (insert_natZF i.1 ▸ hiEq ▸ hkb)]
      exact hstep i

private lemma infCompAvoid_step (hlf : IsZFLocallyFinite V E) {S : ZFSet.{u}} {u₀ : ↥V}
    (_huS : u₀.1 ∉ S) (hinfC : ¬ Finite ↥(CompAvoid V E S u₀.1)) :
    ∃ v₀ : ↥V, (zfSimpleGraph V E).Adj u₀ v₀ ∧ v₀.1 ∉ insert u₀.1 S ∧
      ¬ Finite ↥(CompAvoid V E (insert u₀.1 S) v₀.1) := by
  classical
  by_contra! hfinAll
  let W := {w : ↥(CompAvoid V E S u₀.1) // w.1 ≠ u₀.1}
  have hWinf : ¬ Finite W := fun hfinW ↦ hinfC <| by
    have _ : Finite W := hfinW
    let toOpt : ↥(CompAvoid V E S u₀.1) → Option W := fun w ↦
      if hw : w.1 = u₀.1 then none else some ⟨w, hw⟩
    refine Finite.of_injective toOpt fun w₁ w₂ h ↦ ?_
    by_cases h1 : w₁.1 = u₀.1 <;> by_cases h2 : w₂.1 = u₀.1
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [toOpt, h1, h2, ↓reduceDIte] at h; nomatch h
    · simp only [toOpt, h1, h2, ↓reduceDIte] at h; nomatch h
    · simp only [toOpt, h1, h2, ↓reduceDIte, Option.some.injEq] at h; exact congrArg Subtype.val h
  let N := {v₀ : ↥V // (zfSimpleGraph V E).Adj u₀ v₀ ∧ v₀.1 ∉ insert u₀.1 S}
  have _ : Finite N :=
    let _ := (isZFLocallyFinite_iff.mp hlf u₀).to_subtype
    Finite.of_injective (fun v : N ↦ (⟨v.1, v.2.1⟩ : ↥((zfSimpleGraph V E).neighborSet u₀)))
      fun _ _ h ↦ Subtype.ext (congrArg
        (fun q : ↥((zfSimpleGraph V E).neighborSet u₀) ↦ q.1) h)
  have _ : ∀ v : N, Finite ↥(CompAvoid V E (insert u₀.1 S) v.1.1) :=
    fun v ↦ hfinAll v.1 v.2.1 v.2.2
  have hStep : ∀ w : W, ∃ v : N, w.1.1 ∈ CompAvoid V E (insert u₀.1 S) v.1.1 := fun w ↦ by
    obtain ⟨hwV, k, hkω, hwalk⟩ := ZFSet.mem_sep.mp w.1.2
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hkω
    obtain ⟨x, hx0, hxm, hav, hstep⟩ :=
      (hasZFAvoidWalk_iff_exists_seq (v₀ := ⟨w.1.1, hwV⟩)).mp hwalk
    have hexBack : ∃ d : ℕ, ∃ hd : m - d < m + 1, x ⟨m - d, hd⟩ = u₀ :=
      ⟨m, by omega, (congrArg x (Fin.ext (by simp))).trans hx0⟩
    let d₀ := Nat.find hexBack
    obtain ⟨hd₀_lt, hd₀_eq⟩ := Nat.find_spec hexBack
    have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦ w.2 <| by
      have hmEq : (⟨m - d₀, hd₀_lt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [h0])
      exact congrArg Subtype.val (hd₀_eq.symm.trans (hmEq ▸ hxm)).symm
    have hd₀_le : d₀ ≤ m := by
      by_contra! hgt
      have hmEq : (⟨m - m, by omega⟩ : Fin (m + 1)) = ⟨m - Nat.find hexBack, hd₀_lt⟩ :=
        Fin.ext ((Nat.sub_self m).trans (Nat.sub_eq_zero_of_le hgt.le).symm)
      exact Nat.find_min hexBack hgt ⟨by omega, hmEq ▸ hd₀_eq⟩
    obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le' hd₀_pos
    let i₀ := m - d₀
    let y : Fin (d + 1) → ↥V := fun t ↦ x ⟨i₀ + 1 + t.1, by omega⟩
    have hy_ne : ∀ t : Fin (d + 1), y t ≠ u₀ := fun t ht ↦ Nat.find_min hexBack
      (by omega : m - (i₀ + 1 + t.1) < d₀)
      ⟨by omega, by simpa [show m - (m - (i₀ + 1 + t.1)) = i₀ + 1 + t.1 by omega] using ht⟩
    have hadj0 : (zfSimpleGraph V E).Adj u₀ (y 0) :=
      zfSimpleGraph_adj.mpr ⟨(hy_ne 0).symm, by
        have hs := hstep ⟨i₀, by omega⟩
        have ha : x (Fin.castSucc ⟨i₀, by omega⟩) = u₀ := (congrArg x (Fin.ext rfl)).trans hd₀_eq
        have hb : x (Fin.succ ⟨i₀, by omega⟩) = y 0 := congrArg x (Fin.ext rfl)
        rwa [ha, hb] at hs⟩
    have hy0_notin : (y 0).1 ∉ insert u₀.1 S := fun hmem ↦ (ZFSet.mem_insert_iff.mp hmem).elim
      (fun heq ↦ hy_ne 0 (Subtype.ext heq)) fun hS ↦ hav ⟨i₀ + 1, by omega⟩ hS
    refine ⟨⟨y 0, hadj0, hy0_notin⟩,
      ZFSet.mem_sep.mpr ⟨hwV, natZF d, natZF_mem_omega d,
        (hasZFAvoidWalk_iff_exists_seq (u₀ := y 0) (v₀ := ⟨w.1.1, hwV⟩)).mpr
          ⟨y, rfl, (congrArg x (Fin.ext (by simp [i₀]; omega))).trans hxm,
            fun t hm ↦ (ZFSet.mem_insert_iff.mp hm).elim
              (fun heq ↦ hy_ne t (Subtype.ext heq)) fun hS ↦ hav ⟨i₀ + 1 + t.1, by omega⟩ hS,
            fun j ↦ by
              have hs := hstep ⟨i₀ + 1 + j.1, by omega⟩
              have ha : x (Fin.castSucc ⟨i₀ + 1 + j.1, by omega⟩) = y j.castSucc :=
                congrArg x (Fin.ext rfl)
              have hb : x (Fin.succ ⟨i₀ + 1 + j.1, by omega⟩) = y j.succ :=
                congrArg x (Fin.ext (by simp [Fin.succ]; omega))
              rwa [ha, hb] at hs⟩⟩⟩
  let toSig : W → Σ v : N, ↥(CompAvoid V E (insert u₀.1 S) v.1.1) :=
    fun w ↦ ⟨Classical.choose (hStep w), ⟨w.1.1, Classical.choose_spec (hStep w)⟩⟩
  exact hWinf (Finite.of_injective toSig fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext (congrArg
    (fun q : Σ v : N, ↥(CompAvoid V E (insert u₀.1 S) v.1.1) ↦ q.2.1) h)))

private lemma compAvoid_empty_eq (hconn : IsZFConnected V E) {r₀ : ↥V} :
    CompAvoid V E ∅ r₀.1 = V := by
  ext v; rw [CompAvoid, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.1, fun hvV ↦ ⟨hvV, ?_⟩⟩
  obtain ⟨p⟩ := (isZFConnected_iff.mp hconn) r₀ ⟨v, hvV⟩
  exact ⟨natZF p.length, natZF_mem_omega p.length,
    (hasZFAvoidWalk_iff_exists_seq (u₀ := r₀) (v₀ := ⟨v, hvV⟩)).mpr
      ⟨fun i ↦ p.getVert i.1, p.getVert_zero, p.getVert_length,
        fun _ ↦ ZFSet.notMem_empty _, fun j ↦ (zfSimpleGraph_adj.mp (p.adj_getVert_succ j.2)).2⟩⟩

private def AvoidSet (V t m : ZFSet.{u}) : ZFSet.{u} :=
  V.sep (fun z ↦ ∃ j ∈ m, ZFSet.pair j z ∈ t)

private lemma isDef_avoidSet (hM : M.IsZFModel) (hVM : V ∈ M) :
    IsDefTerm M 2 (fun xs ↦ AvoidSet V (xs 0).1 (xs 1).1) :=
  (isDefTerm_const hVM).sep hM <| (isDefTerm_var 2).bex hM.isTransitiveClass <|
    ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 2)

private lemma isDef_infCompAvoid (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M) :
    (∀ {S v}, S ∈ M → v ∈ M → CompAvoid V E S v ∈ M) ∧
      ZFClass.IsDef M 2 (fun xs ↦ InfCompAvoid M V E (xs 0).1 (xs 1).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let compTerm : (Fin 2 → M) → ZFSet.{u} := fun xs ↦
    V.sep (fun w ↦ ∃ k ∈ ZFSet.omega, HasZFAvoidWalkM M V E (xs 0).1 k (xs 1).1 w)
  have hdefComp : IsDefTerm M 2 compTerm := (isDefTerm_const hVM).sep hM <|
    (isDefTerm_const hrud.omega_mem).bex htr <| isDef_comp4 (isDef_hasZFAvoidWalkM hM hVM hEM)
      (isDefTerm_var 2) (isDefTerm_var 0) (isDefTerm_var 3) (isDefTerm_var 1)
  have hcomp_eq : ∀ S v, CompAvoid V E S v =
      V.sep (fun w ↦ ∃ k ∈ ZFSet.omega, HasZFAvoidWalkM M V E S k v w) := fun S v ↦ by
    ext w; simp only [CompAvoid, ZFSet.mem_sep]
    exact and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun hk ↦
      hasZFAvoidWalk_iff_hasZFAvoidWalkM hM hVM hk
  have hcomp_mem : ∀ {S v}, S ∈ M → v ∈ M → CompAvoid V E S v ∈ M := fun {S v} hSM hvM ↦ by
    rw [hcomp_eq S v]; exact hdefComp.1 ![⟨S, hSM⟩, ⟨v, hvM⟩]
  have hdefCompAvoid : IsDefTerm M 2 (fun xs ↦ CompAvoid V E (xs 0).1 (xs 1).1) :=
    ⟨fun xs ↦ hcomp_mem (xs 0).2 (xs 1).2,
      hdefComp.2.congr fun xs ↦ by dsimp only [compTerm]; rw [← hcomp_eq]⟩
  have hQInf : ZFClass.IsDef M 2 (fun xs ↦ ∃ m ∈ ZFSet.omega, ∃ f : M,
      ZFSet.IsZFBijection m (CompAvoid V E (xs 0).1 (xs 1).1) f.1) :=
    (isDefTerm_const hrud.omega_mem).bex htr <| ZFClass.IsDef.ex <|
      isDef_isZFBijection hM (isDefTerm_var 1)
        (hdefCompAvoid.comp2 (isDefTerm_var 2) (isDefTerm_var 3)) (isDefTerm_var 0)
  exact ⟨hcomp_mem, hQInf.not.congr fun _ ↦ Iff.rfl⟩

private def IsKonigPrefix (M : ZFClass.{u}) (V E R r₀ k t : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc (insert k k) V t ∧ ZFSet.pair ∅ r₀ ∈ t ∧
    ∀ m ∈ k, ∀ a ∈ V, ZFSet.pair m a ∈ t → ∃ b ∈ V, ZFSet.pair (insert m m) b ∈ t ∧
      (b ∉ AvoidSet V t (insert m m) ∧ ({a, b} : ZFSet.{u}) ∈ E ∧
        InfCompAvoid M V E (AvoidSet V t (insert m m)) b) ∧
      ∀ b' ∈ V, (b' ∉ AvoidSet V t (insert m m) ∧ ({a, b'} : ZFSet.{u}) ∈ E ∧
        InfCompAvoid M V E (AvoidSet V t (insert m m)) b') → b' ≠ b → ZFSet.pair b b' ∈ R

private lemma isDef_isKonigPrefix (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    {R r₀ : ZFSet.{u}} (hRM : R ∈ M) (hr₀M : r₀ ∈ M) :
    ZFClass.IsDef M 2 (fun xs ↦ IsKonigPrefix M V E R r₀ (xs 0).1 (xs 1).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hdefAv := isDef_avoidSet (M := M) hM hVM
  have hdefInfCA := (isDef_infCompAvoid hM hVM hEM).2
  dsimp only [IsKonigPrefix]
  exact (((isDefTerm_var 0).succ hM).isFunc hM (isDefTerm_const hVM) (isDefTerm_var 1)).and <|
    (((isDefTerm_const hrud.empty_mem).pair hM (isDefTerm_const hr₀M)).mem
      (isDefTerm_var 1)).and <|
    (isDefTerm_var 0).ball htr <| (isDefTerm_const hVM).ball htr <|
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 3)).imp <|
        (isDefTerm_const hVM).bex htr <|
          ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem
            (isDefTerm_var 4)).and <|
          (let av := hdefAv.comp2 (isDefTerm_var 4) ((isDefTerm_var 2).succ hM)
           ((isDefTerm_var 0).mem av).not.and <|
           (((isDefTerm_var 1).upair hM (isDefTerm_var 0)).mem (isDefTerm_const hEM)).and <|
             isDef_comp2 hdefInfCA av (isDefTerm_var 0)).and <|
          (isDefTerm_const hVM).ball htr <|
            let av' := hdefAv.comp2 (isDefTerm_var 5) ((isDefTerm_var 3).succ hM)
            ((((isDefTerm_var 0).mem av').not.and <|
             (((isDefTerm_var 2).upair hM (isDefTerm_var 0)).mem (isDefTerm_const hEM)).and <|
               isDef_comp2 hdefInfCA av' (isDefTerm_var 0)).imp <|
            ((isDefTerm_var 0).eq (isDefTerm_var 1)).not.imp <|
              ((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hRM))

private lemma isKonigPrefix_unique {R r₀ : ZFSet.{u}}
    (hwo : IsWellOrder ↥V (fun a b ↦ ZFSet.pair a.1 b.1 ∈ R)) {n : ℕ} {t₁ t₂ : ZFSet.{u}}
    (h₁ : IsKonigPrefix M V E R r₀ (natZF n) t₁)
    (h₂ : IsKonigPrefix M V E R r₀ (natZF n) t₂) :
    ∀ j ≤ n, ∀ m ≤ j, ∀ z, ZFSet.pair (natZF m) z ∈ t₁ → ZFSet.pair (natZF m) z ∈ t₂ := by
  obtain ⟨hf₁, h0₁, hs₁⟩ := h₁; obtain ⟨hf₂, h0₂, hs₂⟩ := h₂
  intro j; induction j with
  | zero =>
    intro _ m hm z hz₁; obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact ((hf₁.2 (natZF 0) (mem_insert_natZF_iff.mpr (Nat.zero_le n))).unique hz₁
      (natZF_zero ▸ h0₁)) ▸ natZF_zero ▸ h0₂
  | succ j ih =>
    intro hj1 m hm z hz₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_iff.mpr hm) with hmlt | rfl
    · exact ih (Nat.le_of_succ_le hj1) m (Nat.le_of_lt_succ hmlt) z hz₁
    · have hj_lt : j < n := Nat.lt_of_succ_le hj1
      have hagree : ∀ i ∈ insert (natZF j) (natZF j), ∀ w,
          ZFSet.pair i w ∈ t₁ ↔ ZFSet.pair i w ∈ t₂ := fun i hi w ↦ by
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp (mem_omega_of_mem_mem_omega
          (natZF_mem_omega (j + 1)) (insert_natZF j ▸ hi))
        have hk_le : k ≤ j := mem_insert_natZF_iff.mp hi
        refine ⟨fun hk₁ ↦ ih hj_lt.le k hk_le w hk₁, fun hk₂ ↦ ?_⟩
        obtain ⟨w', hw'₁, _⟩ := hf₁.2 (natZF k) (mem_insert_natZF_iff.mpr (hk_le.trans hj_lt.le))
        exact ((hf₂.2 (natZF k) (mem_insert_natZF_iff.mpr (hk_le.trans hj_lt.le))).unique hk₂
          (ih hj_lt.le k hk_le w' hw'₁)) ▸ hw'₁
      have hav_eq : AvoidSet V t₁ (insert (natZF j) (natZF j)) =
          AvoidSet V t₂ (insert (natZF j) (natZF j)) := by
        ext q; simp only [AvoidSet, ZFSet.mem_sep]
        exact and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun hi ↦ hagree i hi q
      obtain ⟨a, ha₁, _⟩ := hf₁.2 (natZF j) (mem_insert_natZF_iff.mpr hj_lt.le)
      have haV := (ZFSet.pair_mem_prod.mp (hf₁.1 ha₁)).2
      have ha₂ : ZFSet.pair (natZF j) a ∈ t₂ := (hagree (natZF j) (ZFSet.mem_insert _ _) a).mp ha₁
      obtain ⟨b₁, hb₁V, hb₁t, hb₁ok, hb₁min⟩ := hs₁ (natZF j) (mem_natZF_iff.mpr hj_lt) a haV ha₁
      obtain ⟨b₂, hb₂V, hb₂t, hb₂ok, hb₂min⟩ := hs₂ (natZF j) (mem_natZF_iff.mpr hj_lt) a haV ha₂
      have hbEq : b₁ = b₂ := by
        by_contra hne
        exact (hwo.wf.induction (C := fun x : ↥V ↦ ∀ y : ↥V,
            ZFSet.pair x.1 y.1 ∈ R → ZFSet.pair y.1 x.1 ∈ R → False) ⟨b₁, hb₁V⟩
          fun a ih b hab hba ↦ ih b hba a hba hab) ⟨b₂, hb₂V⟩
          (hb₁min b₂ hb₂V (hav_eq ▸ hb₂ok) (Ne.symm hne))
          (hb₂min b₁ hb₁V (hav_eq.symm ▸ hb₁ok) hne)
      have hzEq := (hf₁.2 (natZF (j + 1)) (mem_insert_natZF_iff.mpr hj1)).unique hz₁
        (insert_natZF j ▸ hb₁t)
      rw [hzEq, hbEq, ← insert_natZF j]; exact hb₂t

private lemma isKonigPrefix_unique_at {R r₀ : ZFSet.{u}}
    (hwo : IsWellOrder ↥V (fun a b ↦ ZFSet.pair a.1 b.1 ∈ R)) {n : ℕ} {t₁ t₂ : ZFSet.{u}}
    (h₁ : IsKonigPrefix M V E R r₀ (natZF n) t₁) (h₂ : IsKonigPrefix M V E R r₀ (natZF n) t₂)
    (j : ℕ) (hj : j ≤ n) (z : ZFSet.{u}) (hz₁ : ZFSet.pair (natZF j) z ∈ t₁) :
    ZFSet.pair (natZF j) z ∈ t₂ :=
  isKonigPrefix_unique hwo h₁ h₂ j hj j le_rfl z hz₁

private lemma isKonigPrefix_restrict (hM : M.IsZFModel) (hVM : V ∈ M) {R r₀ : ZFSet.{u}}
    {n : ℕ} {t : ZFSet.{u}} (ht : IsKonigPrefix M V E R r₀ (natZF (n + 1)) t) :
    ∃ t' ∈ M, IsKonigPrefix M V E R r₀ (natZF n) t' ∧
      ∀ j ≤ n, ∀ z, ZFSet.pair (natZF j) z ∈ t' ↔ ZFSet.pair (natZF j) z ∈ t := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨hf, h0, hs⟩ := ht
  let t' := t.sep (fun p ↦ ∃ i ∈ insert (natZF n) (natZF n), ∃ w ∈ V, p = ZFSet.pair i w)
  have ht'M : t' ∈ M := sep_mem_of_isDef hM
    (func_omega_mem_of_mem hM hVM (natZF_mem_omega (n + 1)) hf) <|
    (isDefTerm_const (hrud.succ_mem (hrud.natCast_toZFSet_mem n))).bex htr <|
      (isDefTerm_const hVM).bex htr <|
        (isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))
  have ht'_iff : ∀ i ∈ insert (natZF n) (natZF n), ∀ w,
      ZFSet.pair i w ∈ t' ↔ ZFSet.pair i w ∈ t := fun i hi w ↦
    ZFSet.mem_sep.trans ⟨fun h ↦ h.1, fun hit ↦
      ⟨hit, i, hi, w, (ZFSet.pair_mem_prod.mp (hf.1 hit)).2, rfl⟩⟩
  refine ⟨t', ht'M, ⟨⟨fun p hp ↦ ?_, fun i hi ↦ ?_⟩, ?_, fun m hm a haV hma ↦ ?_⟩,
      fun j hj z ↦ ht'_iff (natZF j) (mem_insert_natZF_iff.mpr hj) z⟩
  · obtain ⟨_, i, hi, w, hw, rfl⟩ := ZFSet.mem_sep.mp hp; exact ZFSet.pair_mem_prod.mpr ⟨hi, hw⟩
  · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp
      (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 1)) (insert_natZF n ▸ hi))
    have hk_lt : k < n + 1 + 1 :=
      Nat.lt_of_le_of_lt (mem_insert_natZF_iff.mp hi) (by omega : n < n + 1 + 1)
    obtain ⟨w, hiw, huniq⟩ := hf.2 (natZF k) (insert_natZF (n + 1) ▸ mem_natZF_iff.mpr hk_lt)
    exact ⟨w, (ht'_iff (natZF k) hi w).mpr hiw, fun w' hw' ↦ huniq w' (ZFSet.mem_sep.mp hw').1⟩
  · exact (ht'_iff ∅ (natZF_zero ▸ mem_insert_natZF_iff.mpr (Nat.zero_le n)) r₀).mpr h0
  · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp
      (mem_omega_of_mem_mem_omega (natZF_mem_omega n) hm)
    have hm1_sub : insert (natZF k) (natZF k) ⊆ insert (natZF n) (natZF n) := fun i hi ↦ by
      obtain ⟨l, rfl⟩ := mem_omega_iff_natZF.mp
        (mem_omega_of_mem_mem_omega (natZF_mem_omega (k + 1)) (insert_natZF k ▸ hi))
      exact mem_insert_natZF_iff.mpr
        (Nat.le_trans (mem_insert_natZF_iff.mp hi) (mem_natZF_iff.mp hm).le)
    have hav_eq : AvoidSet V t' (insert (natZF k) (natZF k)) =
        AvoidSet V t (insert (natZF k) (natZF k)) := by
      ext q; simp only [AvoidSet, ZFSet.mem_sep]
      exact and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun hi ↦
        ht'_iff i (hm1_sub hi) q
    obtain ⟨b, hbV, hmb, hbok, hbmin⟩ := hs (natZF k)
      (mem_natZF_iff.mpr (lt_of_lt_of_le (mem_natZF_iff.mp hm) (Nat.le_succ n)))
      a haV (ZFSet.mem_sep.mp hma).1
    exact ⟨b, hbV, (ht'_iff (insert (natZF k) (natZF k))
        (insert_natZF k ▸ mem_insert_natZF_iff.mpr (mem_natZF_iff.mp hm)) b).mpr hmb,
      hav_eq ▸ hbok, fun b' hb'V hb'ok ↦ hbmin b' hb'V (hav_eq.symm ▸ hb'ok)⟩

private lemma isKonigPrefix_restrict_add (hM : M.IsZFModel) (hVM : V ∈ M) {R r₀ : ZFSet.{u}} :
    ∀ (d n : ℕ) (t : ZFSet.{u}), IsKonigPrefix M V E R r₀ (natZF (n + d)) t →
      ∃ t' ∈ M, IsKonigPrefix M V E R r₀ (natZF n) t' ∧
        ∀ j ≤ n, ∀ z, ZFSet.pair (natZF j) z ∈ t' ↔ ZFSet.pair (natZF j) z ∈ t
  | 0, n, t, ht =>
    ⟨t, func_omega_mem_of_mem hM hVM (natZF_mem_omega n) ht.1, ht, fun _ _ _ ↦ Iff.rfl⟩
  | d + 1, n, t, ht => by
    rw [← Nat.add_assoc] at ht
    obtain ⟨t₁, _, ht₁, hiff₁⟩ := isKonigPrefix_restrict hM hVM ht
    obtain ⟨t₂, ht₂M, ht₂, hiff₂⟩ := isKonigPrefix_restrict_add hM hVM d n t₁ ht₁
    exact ⟨t₂, ht₂M, ht₂, fun j hj z ↦ (hiff₂ j hj z).trans (hiff₁ j (by omega) z)⟩

private lemma isKonigPrefix_exists (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hinf : IsZFInfinite V) (hlf : IsZFLocallyFinite V E) (hconn : IsZFConnected V E)
    {R : ZFSet.{u}} (hwo : IsWellOrder ↥V (fun a b ↦ ZFSet.pair a.1 b.1 ∈ R)) {r₀ : ↥V} :
    ∀ n : ℕ, ∃ t ∈ M, IsKonigPrefix M V E R r₀.1 (natZF n) t ∧
      ∃ x ∈ V, ZFSet.pair (natZF n) x ∈ t ∧ x ∉ AvoidSet V t (natZF n) ∧
        InfCompAvoid M V E (AvoidSet V t (natZF n)) x := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hr₀M : r₀.1 ∈ M := htr.mem_of_mem hVM r₀.2
  have hcomp_mem : ∀ {S v}, S ∈ M → v ∈ M → CompAvoid V E S v ∈ M :=
    (isDef_infCompAvoid (M := M) hM hVM hEM).1
  have hdefAv := isDef_avoidSet (M := M) hM hVM
  intro n; induction n with
  | zero =>
    let t₀ : ZFSet.{u} := {ZFSet.pair ∅ r₀.1}
    have hfn₀ : ZFSet.IsFunc (insert (natZF 0) (natZF 0)) V t₀ :=
      ⟨fun p hp ↦ (ZFSet.mem_singleton.mp hp) ▸
          ZFSet.pair_mem_prod.mpr ⟨natZF_zero ▸ ZFSet.mem_insert _ _, r₀.2⟩,
       fun a ha ↦ by
        obtain rfl : a = ∅ := (ZFSet.mem_insert_iff.mp (natZF_zero ▸ ha)).elim id
          (fun h ↦ (ZFSet.notMem_empty a h).elim)
        exact ⟨r₀.1, ZFSet.mem_singleton.mpr rfl,
          fun w hw ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hw)).2⟩⟩
    have hav0 : AvoidSet V t₀ (natZF 0) = ∅ := by ext z; simp [AvoidSet, natZF_zero]
    have hinf0 : InfCompAvoid M V E ∅ r₀.1 :=
      (infCompAvoid_iff_not_finite hM (hcomp_mem hrud.empty_mem hr₀M)).mpr <| by
        rw [compAvoid_empty_eq hconn]; exact (isZFInfinite_iff.mp hinf).not_finite
    exact ⟨t₀, hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hr₀M),
      ⟨hfn₀, ZFSet.mem_singleton.mpr rfl,
        fun m hm ↦ (ZFSet.notMem_empty m (natZF_zero ▸ hm)).elim⟩,
      r₀.1, r₀.2, natZF_zero ▸ ZFSet.mem_singleton.mpr rfl,
      hav0 ▸ ZFSet.notMem_empty _, hav0 ▸ hinf0⟩
  | succ n ih =>
    obtain ⟨t, htM, ⟨hf, h0, hs⟩, a, haV, hna, ha_notin, ha_inf⟩ := ih
    let S := AvoidSet V t (natZF n)
    have hSM : S ∈ M := hdefAv.1 ![⟨t, htM⟩, ⟨natZF n, hrud.natCast_toZFSet_mem n⟩]
    obtain ⟨v₀, hadj, hv₀_notin, hv₀_inf⟩ := infCompAvoid_step hlf (u₀ := ⟨a, haV⟩) ha_notin
      ((infCompAvoid_iff_not_finite hM (hcomp_mem hSM (htr.mem_of_mem hVM haV))).mp ha_inf)
    let S' := insert a S
    have hS'M : S' ∈ M := hrud.insert_mem (htr.mem_of_mem hVM haV) hSM
    let C : Set ↥V := {w | w.1 ∉ S' ∧ ({a, w.1} : ZFSet.{u}) ∈ E ∧ InfCompAvoid M V E S' w.1}
    have hCne : C.Nonempty := ⟨v₀, hv₀_notin, (zfSimpleGraph_adj.mp hadj).2,
      (infCompAvoid_iff_not_finite hM (hcomp_mem hS'M (htr.mem_of_mem hVM v₀.2))).mpr hv₀_inf⟩
    obtain ⟨b, hbC, hbmin⟩ := hwo.wf.has_min C hCne
    let t' := insert (ZFSet.pair (natZF (n + 1)) b.1) t
    have ht'M : t' ∈ M := hrud.insert_mem
      (hrud.pair_mem (hrud.natCast_toZFSet_mem (n + 1)) (htr.mem_of_mem hVM b.2)) htM
    have hnt_notin : ∀ w, ZFSet.pair (natZF (n + 1)) w ∉ t := fun w hw ↦
      ZFSet.mem_irrefl (natZF (n + 1)) (insert_natZF n ▸ (ZFSet.pair_mem_prod.mp (hf.1 hw)).1)
    have ht'_iff : ∀ i ∈ insert (natZF n) (natZF n), ∀ w,
        ZFSet.pair i w ∈ t' ↔ ZFSet.pair i w ∈ t := fun i hi w ↦
      ⟨fun h ↦ (ZFSet.mem_insert_iff.mp h).elim (fun heq ↦
          (ZFSet.mem_irrefl _ ((ZFSet.pair_injective heq).1 ▸ insert_natZF n ▸ hi)).elim) id,
       fun h ↦ ZFSet.mem_insert_of_mem _ h⟩
    have hS'_eq : AvoidSet V t' (natZF (n + 1)) = S' := by
      ext q; simp only [AvoidSet, S, S', ZFSet.mem_sep, ZFSet.mem_insert_iff]
      refine ⟨fun ⟨hqV, j, hj, hjq⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases ZFSet.mem_insert_iff.mp (insert_natZF n ▸ hj) with rfl | hj
        · exact Or.inl ((hf.2 (natZF n) (ZFSet.mem_insert _ _)).unique
            ((ht'_iff (natZF n) (ZFSet.mem_insert _ _) q).mp hjq) hna)
        · exact Or.inr ⟨hqV, j, hj, (ht'_iff j (ZFSet.mem_insert_of_mem _ hj) q).mp hjq⟩
      · rcases h with rfl | ⟨hqV, j, hj, hjq⟩
        · exact ⟨haV, natZF n, mem_natZF_iff.mpr (Nat.lt_succ_self n),
            ZFSet.mem_insert_of_mem _ hna⟩
        · exact ⟨hqV, j, insert_natZF n ▸ ZFSet.mem_insert_of_mem _ hj,
            ZFSet.mem_insert_of_mem _ hjq⟩
    have hfn' : ZFSet.IsFunc (insert (natZF (n + 1)) (natZF (n + 1))) V t' := by
      refine ⟨fun p hp ↦ (ZFSet.mem_insert_iff.mp hp).elim
          (· ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert _ _, b.2⟩)
          (fun hp ↦ let ⟨_, hj, _, hw, heq⟩ := ZFSet.mem_prod.mp (hf.1 hp)
            heq ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ (insert_natZF n ▸ hj), hw⟩),
        fun i hi ↦ ?_⟩
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
        (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 2)) (insert_natZF (n + 1) ▸ hi))
      rcases Nat.lt_or_eq_of_le (mem_insert_natZF_iff.mp hi) with hlt | rfl
      · obtain ⟨w, hiw, huniq⟩ := hf.2 (natZF m) (insert_natZF n ▸ mem_natZF_iff.mpr hlt)
        exact ⟨w, ZFSet.mem_insert_of_mem _ hiw, fun w' hw' ↦
          huniq w' ((ht'_iff (natZF m) (insert_natZF n ▸ mem_natZF_iff.mpr hlt) w').mp hw')⟩
      · exact ⟨b.1, ZFSet.mem_insert _ _, fun w' hw' ↦ (ZFSet.mem_insert_iff.mp hw').elim
          (fun heq ↦ (ZFSet.pair_injective heq).2) fun hw't ↦ (hnt_notin w' hw't).elim⟩
    refine ⟨t', ht'M, ⟨hfn', ZFSet.mem_insert_of_mem _ h0, fun m hm c hcV hmc ↦ ?_⟩,
      b.1, b.2, ZFSet.mem_insert _ _, hS'_eq ▸ hbC.1, hS'_eq ▸ hbC.2.2⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp
      (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 1)) hm)
    rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_natZF_iff.mp hm) with hlt | hkeq
    · have hmk_sub : insert (natZF k) (natZF k) ⊆ insert (natZF n) (natZF n) := fun i hi ↦ by
        obtain ⟨l, rfl⟩ := mem_omega_iff_natZF.mp
          (mem_omega_of_mem_mem_omega (natZF_mem_omega (k + 1)) (insert_natZF k ▸ hi))
        exact mem_insert_natZF_iff.mpr (Nat.le_trans (mem_insert_natZF_iff.mp hi) hlt.le)
      have hav_eq : AvoidSet V t' (insert (natZF k) (natZF k)) =
          AvoidSet V t (insert (natZF k) (natZF k)) := by
        ext q; simp only [AvoidSet, ZFSet.mem_sep]
        exact and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun hi ↦
          ht'_iff i (hmk_sub hi) q
      obtain ⟨d, hdV, hkd, hdok, hdmin⟩ := hs (natZF k) (mem_natZF_iff.mpr hlt) c hcV
        ((ht'_iff (natZF k) (mem_insert_natZF_iff.mpr hlt.le) c).mp hmc)
      exact ⟨d, hdV, ZFSet.mem_insert_of_mem _ hkd, hav_eq ▸ hdok,
        fun d' hd'V hd'ok ↦ hdmin d' hd'V (hav_eq.symm ▸ hd'ok)⟩
    · rw [hkeq] at hmc ⊢
      obtain rfl : c = a := (hf.2 (natZF n) (ZFSet.mem_insert _ _)).unique
        ((ht'_iff (natZF n) (ZFSet.mem_insert _ _) c).mp hmc) hna
      rw [insert_natZF n, hS'_eq]
      refine ⟨b.1, b.2, ZFSet.mem_insert _ _, hbC, fun b' hb'V hb'ok hne ↦ ?_⟩
      by_contra hnot
      exact hne (congrArg Subtype.val
        (hwo.trichotomous ⟨b', hb'V⟩ b (fun h ↦ hbmin ⟨b', hb'V⟩ hb'ok h) hnot))

/-- Under $\mathsf{AC}_{\mathrm{fin}}^\omega$, König's infinity lemma holds in `M`. -/
theorem satisfiesCountableACFin_implies_konig (hM : M.IsZFModel)
    (hac : SatisfiesCountableACFin M) : SatisfiesKonigRayChoice M := by
  rw [satisfiesKonigRayChoice_iff]
  intro V hVM E hEM hG hinf hlf hconn
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨R, hRM, hwo⟩ := (isZFWellOrderable_iff_exists_wellOrder hM hVM).mp
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
      hM hac hVM hEM hG hinf hlf hconn).2
  obtain ⟨r₀⟩ := (isZFConnected_iff.mp hconn).nonempty; have hr₀M := htr.mem_of_mem hVM r₀.2
  let Rf : ZFSet.{u} → ZFSet.{u} → Prop := fun m z ↦
    ∃ t : M, IsKonigPrefix M V E R r₀.1 m t.1 ∧ ZFSet.pair m z ∈ t.1
  have hdefRf : ZFClass.IsDef M 2 (fun xs ↦ Rf (xs 1).1 (xs 0).1) := ZFClass.IsDef.ex <|
    ((isDef_isKonigPrefix hM hVM hEM hRM hr₀M).relabel ![2, 0]).and <|
      ((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 0)
  let f := (ZFSet.omega.prod V).sep
    (fun p ↦ ∃ m ∈ ZFSet.omega, ∃ z ∈ V, p = ZFSet.pair m z ∧ Rf m z)
  have hfM : f ∈ M := sep_graph_mem hM hrud.omega_mem hVM hdefRf
  have hf_iff : ∀ m : ℕ, ∀ z, ZFSet.pair (natZF m) z ∈ f ↔
      z ∈ V ∧ ∃ t : M, IsKonigPrefix M V E R r₀.1 (natZF m) t.1 ∧
        ZFSet.pair (natZF m) z ∈ t.1 := fun m z ↦
    ⟨fun h ↦ let hzV := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h).1).2
      ⟨hzV, (mem_sep_pair_iff (R := Rf) (natZF_mem_omega m) hzV).mp h⟩,
     fun ⟨hzV, h⟩ ↦ (mem_sep_pair_iff (R := Rf) (natZF_mem_omega m) hzV).mpr h⟩
  have hlt_ne : ∀ {k₁ k₂ : ℕ} {z₁ z₂ : ZFSet.{u}}, k₁ < k₂ →
      ZFSet.pair (natZF k₁) z₁ ∈ f → ZFSet.pair (natZF k₂) z₂ ∈ f → z₁ ≠ z₂ := by
    rintro k₁ k₂ z₁ z₂ hlt h₁ h₂ rfl
    obtain ⟨hz₁V, t₁, hkp₁, hkt₁⟩ := (hf_iff k₁ z₁).mp h₁
    obtain ⟨_, t₂, hkp₂, hkt₂⟩ := (hf_iff k₂ z₁).mp h₂
    obtain ⟨t₂', _, hkp₂', x₂, _, hk₂x₂, hx₂_notin, _⟩ :=
      isKonigPrefix_exists hM hVM hEM hinf hlf hconn hwo (r₀ := r₀) k₂
    have hzxEq : z₁ = x₂ := (hkp₂'.1.2 (natZF k₂) (ZFSet.mem_insert _ _)).unique
      (isKonigPrefix_unique_at hwo hkp₂ hkp₂' k₂ le_rfl z₁ hkt₂) hk₂x₂
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨t₁', _, hkp₁', hiff₁'⟩ :=
      isKonigPrefix_restrict_add hM hVM (d + 1) k₁ t₂' ((by omega : k₁ + (d + 1) = k₂) ▸ hkp₂')
    exact hx₂_notin (hzxEq ▸ ZFSet.mem_sep.mpr ⟨hz₁V, natZF k₁, mem_natZF_iff.mpr hlt,
      (hiff₁' k₁ le_rfl z₁).mp (isKonigPrefix_unique_at hwo hkp₁ hkp₁' k₁ le_rfl z₁ hkt₁)⟩)
  refine hasZFRay_iff_exists_zfInjection.mpr ⟨f, hfM, ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1,
      fun m hm ↦ ?_⟩, fun m₁ hm₁ m₂ hm₂ z h₁ h₂ ↦ ?_⟩, fun m u v hu hv ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hm
    obtain ⟨t, htM, hkp, x, hxV, hkx, _⟩ :=
      isKonigPrefix_exists hM hVM hEM hinf hlf hconn hwo (r₀ := r₀) k
    refine ⟨x, (hf_iff k x).mpr ⟨hxV, ⟨t, htM⟩, hkp, hkx⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, t', hkp', hky⟩ := (hf_iff k y).mp hy
    exact (hkp'.1.2 (natZF k) (ZFSet.mem_insert _ _)).unique hky
      (isKonigPrefix_unique_at hwo hkp hkp' k le_rfl x hkx)
  · obtain ⟨k₁, rfl⟩ := mem_omega_iff_natZF.mp hm₁
    obtain ⟨k₂, rfl⟩ := mem_omega_iff_natZF.mp hm₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (hlt_ne hlt h₁ h₂ rfl).elim
    · rfl
    · exact (hlt_ne hgt h₂ h₁ rfl).elim
  · obtain ⟨huV, t₁, hkp₁, hmu⟩ := (hf_iff m u).mp hu
    obtain ⟨_, t₂, hkp₂, hmv⟩ := (hf_iff (m + 1) v).mp hv
    obtain ⟨t₁', _, hkp₁', hiff₁'⟩ := isKonigPrefix_restrict hM hVM hkp₂
    have hmu₂ : ZFSet.pair (natZF m) u ∈ t₂.1 :=
      (hiff₁' m le_rfl u).mp (isKonigPrefix_unique_at hwo hkp₁ hkp₁' m le_rfl u hmu)
    obtain ⟨b, _, hmb, ⟨_, hE, _⟩, _⟩ :=
      hkp₂.2.2 (natZF m) (mem_natZF_iff.mpr (Nat.lt_succ_self m)) u huV hmu₂
    exact (hkp₂.1.2 (natZF (m + 1)) (ZFSet.mem_insert _ _)).unique
      (insert_natZF m ▸ hmb) hmv ▸ hE

/-! ### 3. König's Lemma Implies $\mathsf{AC}_{\mathrm{fin}}^\omega$ -/

private def IsGoodTreePrefix (fam Rng U n f : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc n U f ∧ ∀ i ∈ n, ∀ A ∈ Rng, ZFSet.pair i A ∈ fam →
    ∀ y ∈ U, ZFSet.pair i y ∈ f → y ∈ A

private lemma konigTree_isDef_prefix (hM : M.IsZFModel) {fam Rng U : ZFSet.{u}}
    (hfamM : fam ∈ M) (hRngM : Rng ∈ M) (hUM : U ∈ M) :
    ZFClass.IsDef M 2 (fun xs ↦ IsGoodTreePrefix fam Rng U (xs 0).1 (xs 1).1) :=
  ((isDefTerm_var 0).isFunc hM (isDefTerm_const hUM) (isDefTerm_var 1)).and <|
    (isDefTerm_var 0).ball hM.isTransitiveClass <|
      (isDefTerm_const hRngM).ball hM.isTransitiveClass <|
        (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).imp <|
          (isDefTerm_const hUM).ball hM.isTransitiveClass <|
            (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 4)).imp <|
              (isDefTerm_var 0).mem (isDefTerm_var 1)

private lemma konigTree_isDef_step (hM : M.IsZFModel) {P : ZFSet.{u}} (hPM : P ∈ M) :
    ZFClass.IsDef M 2 (fun xs ↦ ∃ n ∈ ZFSet.omega, ∃ f ∈ P, ∃ g ∈ P,
      (xs 0).1 = ZFSet.pair n f ∧ (xs 1).1 = ZFSet.pair (insert n n) g ∧ ∀ q ∈ f, q ∈ g) :=
  let htr := hM.isTransitiveClass
  (isDefTerm_const hM.isRudimentaryClosed.omega_mem).bex htr <|
    (isDefTerm_const hPM).bex htr <| (isDefTerm_const hPM).bex htr <|
      ((isDefTerm_var 3).eq ((isDefTerm_var 2).pair hM (isDefTerm_var 1))).and <|
      ((isDefTerm_var 4).eq (((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0))).and <|
      (isDefTerm_var 1).ball htr ((isDefTerm_var 0).mem (isDefTerm_var 1))

private lemma konigTree_down_eq {fam Rng U : ZFSet.{u}} {k : ℕ} {f₁ f₂ g : ZFSet.{u}}
    (h₁ : IsGoodTreePrefix fam Rng U (natZF k) f₁)
    (h₂ : IsGoodTreePrefix fam Rng U (natZF k) f₂)
    (hg : ZFSet.IsFunc (natZF (k + 1)) U g)
    (hs₁ : ∀ q ∈ f₁, q ∈ g) (hs₂ : ∀ q ∈ f₂, q ∈ g) : f₁ = f₂ := by
  have hsub : ∀ {a b : ZFSet.{u}}, IsGoodTreePrefix fam Rng U (natZF k) a →
      IsGoodTreePrefix fam Rng U (natZF k) b →
      (∀ q ∈ a, q ∈ g) → (∀ q ∈ b, q ∈ g) → a ⊆ b := fun ha hb has hbs q hq ↦ by
    obtain ⟨i, hi, _, _, rfl⟩ := ZFSet.mem_prod.mp (ha.1.1 hq)
    obtain ⟨y', hiy', _⟩ := hb.1.2 i hi
    have hik1 : i ∈ natZF (k + 1) := insert_natZF k ▸ ZFSet.mem_insert_of_mem _ hi
    exact (hg.2 i hik1).unique (has _ hq) (hbs _ hiy') ▸ hiy'
  exact ZFSet.ext fun q ↦ ⟨fun hq ↦ hsub h₁ h₂ hs₁ hs₂ hq, fun hq ↦ hsub h₂ h₁ hs₂ hs₁ hq⟩

private lemma konigTree_up_eq {k : ℕ} {U f g₁ g₂ y : ZFSet.{u}}
    (hf : ZFSet.IsFunc (natZF k) U f)
    (hg₁ : ZFSet.IsFunc (natZF (k + 1)) U g₁) (hg₂ : ZFSet.IsFunc (natZF (k + 1)) U g₂)
    (hs₁ : ∀ q ∈ f, q ∈ g₁) (hs₂ : ∀ q ∈ f, q ∈ g₂)
    (hy₁ : ZFSet.pair (natZF k) y ∈ g₁) (hy₂ : ZFSet.pair (natZF k) y ∈ g₂) : g₁ = g₂ := by
  have hsub : ∀ {a b : ZFSet.{u}}, ZFSet.IsFunc (natZF (k + 1)) U a →
      ZFSet.IsFunc (natZF (k + 1)) U b → (∀ q ∈ f, q ∈ a) → (∀ q ∈ f, q ∈ b) →
      ZFSet.pair (natZF k) y ∈ a → ZFSet.pair (natZF k) y ∈ b → a ⊆ b :=
    fun ha hb has hbs hya hyb q hq ↦ by
      obtain ⟨i, hi, _, _, rfl⟩ := ZFSet.mem_prod.mp (ha.1 hq)
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
        (mem_omega_of_mem_mem_omega (natZF_mem_omega (k + 1)) hi)
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_natZF_iff.mp hi) with hlt | hmk
      · obtain ⟨z', hmz', _⟩ := hf.2 (natZF m) (mem_natZF_iff.mpr hlt)
        exact (ha.2 (natZF m) hi).unique hq (has _ hmz') ▸ hbs _ hmz'
      · exact (ha.2 (natZF m) hi).unique hq (hmk ▸ hya) ▸ (hmk ▸ hyb)
  exact ZFSet.ext fun q ↦ ⟨fun hq ↦ hsub hg₁ hg₂ hs₁ hs₂ hy₁ hy₂ hq,
    fun hq ↦ hsub hg₂ hg₁ hs₂ hs₁ hy₂ hy₁ hq⟩

/-- König's infinity lemma implies $\mathsf{AC}_{\mathrm{fin}}^\omega$ in `M`. -/
theorem konig_implies_satisfiesCountableACFin (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesCountableACFin M := by
  refine (satisfiesCountableACFin_iff_forall_disjoint_omega_family hM).mpr
    fun U fam hfamM hfamFn hne hfin _ ↦ ?_
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRngM : Rng ∈ M := zfRange_mem hM hfamM
  let U' := Rng.sUnion; have hU'M : U' ∈ M := hrud.sUnion_mem hRngM
  let P := (ZFSet.omega.prod U').powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hrud.omega_mem hU'M)
  let VT := (ZFSet.omega.prod P).sep (fun p ↦ ∃ n ∈ ZFSet.omega, ∃ f ∈ P,
    p = ZFSet.pair n f ∧ IsGoodTreePrefix fam Rng U' n f)
  have hVTM : VT ∈ M := sep_graph_mem hM hrud.omega_mem hPM (R := IsGoodTreePrefix fam Rng U')
    ((konigTree_isDef_prefix hM hfamM hRngM hU'M).relabel ![1, 0])
  have hVT_iff : ∀ {n f}, ZFSet.pair n f ∈ VT ↔
      n ∈ ZFSet.omega ∧ f ∈ P ∧ IsGoodTreePrefix fam Rng U' n f := fun {n f} ↦
    ⟨fun h ↦ let hp := ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h).1
      ⟨hp.1, hp.2, (mem_sep_pair_iff (R := IsGoodTreePrefix fam Rng U') hp.1 hp.2).mp h⟩,
     fun ⟨hn, hf, hgp⟩ ↦ (mem_sep_pair_iff (R := IsGoodTreePrefix fam Rng U') hn hf).mpr hgp⟩
  let StepRel : ZFSet.{u} → ZFSet.{u} → Prop := fun u v ↦ ∃ n ∈ ZFSet.omega, ∃ f ∈ P, ∃ g ∈ P,
    u = ZFSet.pair n f ∧ v = ZFSet.pair (insert n n) g ∧ ∀ q ∈ f, q ∈ g
  have hStep_ne : ∀ {u v}, StepRel u v → u ≠ v := fun ⟨n, _, f, _, g, _, hu, hv, _⟩ h ↦
    ZFSet.mem_irrefl n ((ZFSet.ext_iff.mp
      (ZFSet.pair_injective (hu.symm.trans (h.trans hv))).1 n).mpr (ZFSet.mem_insert n n))
  let ET := (VT.powerset.sep (· ∈ M)).sep (fun e ↦
    ∃ u ∈ VT, ∃ v ∈ VT, e = ({u, v} : ZFSet.{u}) ∧ StepRel u v)
  have hETM : ET ∈ M := sep_mem_of_isDef hM (hM.satisfiesPowerset VT hVTM) <|
    (isDefTerm_const hVTM).bex htr <| (isDefTerm_const hVTM).bex htr <|
      ((isDefTerm_var 2).eq ((isDefTerm_var 1).upair hM (isDefTerm_var 0))).and
        ((konigTree_isDef_step hM hPM).relabel ![1, 0])
  have hET_iff : ∀ {u v}, u ∈ VT → v ∈ VT →
      (({u, v} : ZFSet.{u}) ∈ ET ↔ StepRel u v ∨ StepRel v u) := fun {u v} hu hv ↦ by
    have hcomm : ∀ x y : ZFSet.{u}, ({x, y} : ZFSet.{u}) = {y, x} :=
      fun _ _ ↦ ZFSet.ext fun _ ↦ by simp [or_comm]
    refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, u', _, v', _, heq, hstep⟩ := ZFSet.mem_sep.mp he
      have mem2 : ∀ {x a b : ZFSet.{u}}, x ∈ ({a, b} : ZFSet.{u}) → x = a ∨ x = b :=
        fun hx ↦ (ZFSet.mem_insert_iff.mp hx).imp id ZFSet.mem_singleton.mp
      rcases mem2 ((ZFSet.ext_iff.mp heq u).mp (ZFSet.mem_insert _ _)) with rfl | rfl <;>
        rcases mem2 ((ZFSet.ext_iff.mp heq v).mp
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))) with rfl | rfl
      · rcases mem2 ((ZFSet.ext_iff.mp heq.symm v').mp
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))) with h | h <;>
          exact (hStep_ne hstep h.symm).elim
      · exact Or.inl hstep
      · exact Or.inr hstep
      · rcases mem2 ((ZFSet.ext_iff.mp heq.symm u').mp (ZFSet.mem_insert _ _)) with h | h <;>
          exact (hStep_ne hstep h).elim
    · have mkMem : ({u, v} : ZFSet.{u}) ∈ VT.powerset.sep (· ∈ M) := ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_powerset.mpr fun z hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
            (· ▸ hu) fun h2 ↦ ZFSet.mem_singleton.mp h2 ▸ hv,
          hrud.upair_mem (htr.mem_of_mem hVTM hu) (htr.mem_of_mem hVTM hv)⟩
      exact h.elim (fun hs ↦ ZFSet.mem_sep.mpr ⟨mkMem, u, hu, v, hv, rfl, hs⟩)
        fun hs ↦ ZFSet.mem_sep.mpr ⟨mkMem, v, hv, u, hu, hcomm u v, hs⟩
  have hGVT : IsZFGraph VT ET := isZFGraph_iff.mpr fun e he ↦
    let ⟨_, u, hu, v, hv, heq, hstep⟩ := ZFSet.mem_sep.mp he
    ⟨u, hu, v, hv, hStep_ne hstep, heq⟩
  have hvt_dec : ∀ w : ↥VT, ∃ k : ℕ, ∃ f ∈ P,
      w.1 = ZFSet.pair (natZF k) f ∧ IsGoodTreePrefix fam Rng U' (natZF k) f := fun w ↦ by
    obtain ⟨_, n, hnω, f, hfP, hweq, hgp⟩ := ZFSet.mem_sep.mp w.2
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnω; exact ⟨k, f, hfP, hweq, hgp⟩
  let lvl : ↥VT → ℕ := fun w ↦ Classical.choose (hvt_dec w)
  let fn : ↥VT → ZFSet.{u} := fun w ↦ Classical.choose (Classical.choose_spec (hvt_dec w))
  have hvt_spec : ∀ w : ↥VT, fn w ∈ P ∧ w.1 = ZFSet.pair (natZF (lvl w)) (fn w) ∧
      IsGoodTreePrefix fam Rng U' (natZF (lvl w)) (fn w) :=
    fun w ↦ Classical.choose_spec (Classical.choose_spec (hvt_dec w))
  have hvt_eq : ∀ {w : ↥VT} {k : ℕ} {f : ZFSet.{u}},
      w.1 = ZFSet.pair (natZF k) f → lvl w = k ∧ fn w = f := fun {w k f} hw ↦ by
    obtain ⟨hk, hf⟩ := ZFSet.pair_injective ((hvt_spec w).2.1.symm.trans hw)
    exact ⟨natZF_injective hk, hf⟩
  have hadj_cases : ∀ {u v : ↥VT}, (zfSimpleGraph VT ET).Adj u v →
      (lvl v = lvl u + 1 ∧ ∀ q ∈ fn u, q ∈ fn v) ∨
        (lvl u = lvl v + 1 ∧ ∀ q ∈ fn v, q ∈ fn u) := fun {u v} hadj ↦ by
    rcases (hET_iff u.2 v.2).mp (zfSimpleGraph_adj.mp hadj).2 with
        ⟨n, hnω, f, _, g, _, hu, hv, hsub⟩ | ⟨n, hnω, f, _, g, _, hv, hu, hsub⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnω
      obtain ⟨hk1, hf1⟩ := hvt_eq hu; obtain ⟨hk2, hf2⟩ := hvt_eq (insert_natZF k ▸ hv)
      exact Or.inl ⟨hk2.trans (congrArg (· + 1) hk1.symm), hf1 ▸ hf2 ▸ hsub⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnω
      obtain ⟨hk1, hf1⟩ := hvt_eq hv; obtain ⟨hk2, hf2⟩ := hvt_eq (insert_natZF k ▸ hu)
      exact Or.inr ⟨hk2.trans (congrArg (· + 1) hk1.symm), hf1 ▸ hf2 ▸ hsub⟩
  have hinfVT : IsZFInfinite VT := isZFInfinite_iff.mpr <| by
    let pick : ℕ → ↥VT := fun n ↦
      let c : Fin n → ↥U' := fun i ↦
        let hAi := hfamFn.2 (natZF i.1) (natZF_mem_omega i.1)
        let hex := (ZFSet.eq_empty_or_nonempty _).resolve_left
          (hne _ (natZF_mem_omega i.1) _ (Classical.choose_spec hAi).1)
        ⟨Classical.choose hex, ZFSet.mem_sUnion.mpr
          ⟨_, mem_zfRange.mpr ⟨_, (Classical.choose_spec hAi).1⟩, Classical.choose_spec hex⟩⟩
      let e := finEquivNatZF.{u} n
      let f := ZFSet.range fun i : Fin n ↦ ZFSet.pair (e i).1 (c i).1
      have hfn := isFunc_fin_range e c
      have hfP : f ∈ P := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun p hp ↦
          let ⟨_, hj, _, hy, hpEq⟩ := ZFSet.mem_prod.mp (hfn.1.1 hp)
          hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨mem_omega_of_mem_mem_omega (natZF_mem_omega n) hj, hy⟩,
        func_fin_mem_of_mem hM hU'M hfn.1⟩
      have hgp : IsGoodTreePrefix fam Rng U' (natZF n) f :=
        ⟨hfn.1, fun i hi A _ hiA y _ hiy ↦ by
          obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
          have hjEq : natZF j.1 = i := congrArg Subtype.val hj
          have hiy' : ZFSet.pair (e j).1 y ∈ f := by
            rw [show (e j).1 = natZF j.1 from rfl, hjEq]; exact hiy
          rw [(hfn.2 j y).mp hiy']
          let hAi := hfamFn.2 (natZF j.1) (natZF_mem_omega j.1)
          exact hAi.unique (hjEq.symm ▸ hiA) (Classical.choose_spec hAi).1 ▸
            Classical.choose_spec ((ZFSet.eq_empty_or_nonempty _).resolve_left
              (hne (natZF j.1) (natZF_mem_omega j.1) _ (Classical.choose_spec hAi).1))⟩
      ⟨ZFSet.pair (natZF n) f, hVT_iff.mpr ⟨natZF_mem_omega n, hfP, hgp⟩⟩
    exact Infinite.of_injective pick fun m n h ↦
      natZF_injective (ZFSet.pair_injective (congrArg Subtype.val h)).1
  have hlfVT : IsZFLocallyFinite VT ET := isZFLocallyFinite_iff.mpr fun u ↦ by
    let k := lvl u; have hAk := hfamFn.2 (natZF k) (natZF_mem_omega k)
    let A := Classical.choose hAk; have hkA : ZFSet.pair (natZF k) A ∈ fam :=
      (Classical.choose_spec hAk).1
    have _ : Finite ↥A := hfin (natZF k) (natZF_mem_omega k) A hkA
    let toOpt : ↥((zfSimpleGraph VT ET).neighborSet u) → Option ↥A := fun w ↦
      if hdown : lvl u = lvl w.1 + 1 then none else
      let hw1 : lvl w.1 = k + 1 := (hadj_cases w.2).resolve_right (fun h ↦ hdown h.1) |>.1
      let hy := (hvt_spec w.1).2.2.1.2 (natZF k) (hw1 ▸ mem_natZF_iff.mpr (Nat.lt_succ_self k))
      have hky : ZFSet.pair (natZF k) (Classical.choose hy) ∈ fn w.1 :=
        (Classical.choose_spec hy).1
      some ⟨Classical.choose hy, (hvt_spec w.1).2.2.2 (natZF k)
        (hw1 ▸ mem_natZF_iff.mpr (Nat.lt_succ_self k))
        A (mem_zfRange.mpr ⟨natZF k, hkA⟩) hkA _
        (ZFSet.pair_mem_prod.mp ((hvt_spec w.1).2.2.1.1 hky)).2 hky⟩
    refine Set.finite_coe_iff.mp (Finite.of_injective toOpt fun w₁ w₂ h ↦ ?_)
    dsimp only [toOpt] at h
    by_cases h1 : lvl u = lvl w₁.1 + 1 <;> by_cases h2 : lvl u = lvl w₂.1 + 1
    · have hc₁ := (hadj_cases w₁.2).resolve_left fun ha ↦ by omega
      have hc₂ := (hadj_cases w₂.2).resolve_left fun ha ↦ by omega
      have hlv : lvl w₂.1 = lvl w₁.1 := by omega
      have hfnEq := konigTree_down_eq (hvt_spec w₁.1).2.2 (hlv ▸ (hvt_spec w₂.1).2.2)
        (h1 ▸ (hvt_spec u).2.2.1) hc₁.2 hc₂.2
      exact Subtype.ext (Subtype.ext ((hvt_spec w₁.1).2.1.trans
        (hfnEq ▸ (hlv ▸ (hvt_spec w₂.1).2.1).symm)))
    · simp only [eq_true h1, eq_false h2, ↓reduceDIte] at h; cases h
    · simp only [eq_false h1, eq_true h2, ↓reduceDIte] at h; cases h
    · simp only [eq_false h1, eq_false h2, ↓reduceDIte, Option.some.injEq] at h
      have hc₁ := (hadj_cases w₁.2).resolve_right fun ha ↦ h1 ha.1
      have hc₂ := (hadj_cases w₂.2).resolve_right fun ha ↦ h2 ha.1
      have hkm := mem_natZF_iff.mpr (Nat.lt_succ_self k)
      have hy₁ := Classical.choose_spec ((hvt_spec w₁.1).2.2.1.2 (natZF k) (hc₁.1 ▸ hkm))
      have hy₂ := Classical.choose_spec ((hvt_spec w₂.1).2.2.1.2 (natZF k) (hc₂.1 ▸ hkm))
      have hyEq : Classical.choose ((hvt_spec w₁.1).2.2.1.2 (natZF k) (hc₁.1 ▸ hkm)) =
          Classical.choose ((hvt_spec w₂.1).2.2.1.2 (natZF k) (hc₂.1 ▸ hkm)) :=
        congrArg Subtype.val h
      have hfnEq := konigTree_up_eq (hvt_spec u).2.2.1 (hc₁.1 ▸ (hvt_spec w₁.1).2.2.1)
        (hc₂.1 ▸ (hvt_spec w₂.1).2.2.1) hc₁.2 hc₂.2 hy₁.1 (hyEq ▸ hy₂.1)
      exact Subtype.ext (Subtype.ext ((hc₁.1 ▸ (hvt_spec w₁.1).2.1).trans
        (hfnEq ▸ (hc₂.1 ▸ (hvt_spec w₂.1).2.1).symm)))
  have h0P : (∅ : ZFSet.{u}) ∈ P := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_powerset.mpr fun _ h ↦ (ZFSet.notMem_empty _ h).elim, hrud.empty_mem⟩
  let root : ↥VT := ⟨ZFSet.pair (natZF 0) ∅, hVT_iff.mpr ⟨natZF_mem_omega 0, h0P,
    ⟨⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
        fun _ h ↦ (ZFSet.notMem_empty _ (natZF_zero ▸ h)).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ (natZF_zero ▸ h)).elim⟩⟩⟩
  have hreach : ∀ k : ℕ, ∀ w : ↥VT, lvl w = k → (zfSimpleGraph VT ET).Reachable root w := by
    intro k; induction k with
    | zero =>
      intro w hw
      have hfn0 : fn w = ∅ := ZFSet.ext fun q ↦ ⟨fun hq ↦
        let ⟨a, ha, _⟩ := ZFSet.mem_prod.mp ((hw ▸ (hvt_spec w).2.2.1).1 hq)
        (ZFSet.notMem_empty a (natZF_zero ▸ ha)).elim, fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
      rw [show w = root from Subtype.ext ((hvt_spec w).2.1.trans (by rw [hw, hfn0]))]
    | succ k ih =>
      intro w hw
      let f' := (fn w).sep (fun p ↦ ∃ i ∈ natZF k, ∃ y ∈ U', p = ZFSet.pair i y)
      have hf'M : f' ∈ M := sep_mem_of_isDef hM (ZFSet.mem_sep.mp (hvt_spec w).1).2 <|
        (isDefTerm_const (hrud.natCast_toZFSet_mem k)).bex htr <|
          (isDefTerm_const hU'M).bex htr <|
            (isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))
      have hf'P : f' ∈ P := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun p hp ↦
        ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp (hvt_spec w).1).1 (ZFSet.mem_sep.mp hp).1, hf'M⟩
      have hk_sub : natZF.{u} k ⊆ natZF (k + 1) := fun i hi ↦ by
        obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
          (mem_omega_of_mem_mem_omega (natZF_mem_omega k) hi)
        exact mem_natZF_iff.mpr (Nat.lt_succ_of_lt (mem_natZF_iff.mp hi))
      have hf'gp : IsGoodTreePrefix fam Rng U' (natZF k) f' :=
        ⟨⟨fun _ hp ↦ let ⟨_, i, hi, y, hy, heq⟩ := ZFSet.mem_sep.mp hp
            heq ▸ ZFSet.pair_mem_prod.mpr ⟨hi, hy⟩,
          fun i hi ↦ let ⟨y, hiy, huniq⟩ := (hw ▸ (hvt_spec w).2.2.1).2 i (hk_sub hi)
            ⟨y, ZFSet.mem_sep.mpr ⟨hiy, i, hi, y,
                (ZFSet.pair_mem_prod.mp ((hvt_spec w).2.2.1.1 hiy)).2, rfl⟩,
              fun y' hy' ↦ huniq y' (ZFSet.mem_sep.mp hy').1⟩⟩,
         fun i hi A hAR hiA y hyU' hiy ↦
          (hw ▸ (hvt_spec w).2.2).2 i (hk_sub hi) A hAR hiA y hyU' (ZFSet.mem_sep.mp hiy).1⟩
      let u : ↥VT := ⟨ZFSet.pair (natZF k) f', hVT_iff.mpr ⟨natZF_mem_omega k, hf'P, hf'gp⟩⟩
      have hstep : StepRel u.1 w.1 := ⟨natZF k, natZF_mem_omega k, f', hf'P, fn w, (hvt_spec w).1,
        rfl, insert_natZF k ▸ hw ▸ (hvt_spec w).2.1, fun _ hq ↦ (ZFSet.mem_sep.mp hq).1⟩
      exact (ih u (hvt_eq rfl).1).trans
        (zfSimpleGraph_adj.mpr ⟨fun h ↦ hStep_ne hstep (congrArg Subtype.val h),
          (hET_iff u.2 w.2).mpr (Or.inl hstep)⟩).reachable
  have hconnVT : IsZFConnected VT ET := by
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach (lvl u) u rfl).symm.trans (hreach (lvl v) v rfl), ⟨root⟩⟩
  obtain ⟨r, hrRay, hrfM⟩ := hasZFRay_iff.mp
    ((satisfiesKonigRayChoice_iff.mp hk) VT hVTM ET hETM hGVT hinfVT hlfVT hconnVT)
  rw [SimpleGraph.isRay_iff] at hrRay
  let rf := ZFSet.iUnion fun n : ℕ ↦ {ZFSet.pair (natZF.{u} n) (r n).1}
  change rf ∈ M at hrfM
  have hrf_mem : ∀ n : ℕ, ZFSet.pair (natZF n) (r n).1 ∈ rf := fun n ↦
    ZFSet.mem_iUnion.mpr ⟨n, ZFSet.mem_singleton.mpr rfl⟩
  have hrf_eq : ∀ {n : ℕ} {w : ZFSet.{u}}, ZFSet.pair (natZF n) w ∈ rf → w = (r n).1 :=
    fun hw ↦ let ⟨_, hm⟩ := ZFSet.mem_iUnion.mp hw
      let ⟨hnm, hwr⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hm)
      hwr.trans (congrArg (fun k ↦ (r k).1) (natZF_injective hnm.symm))
  have hup_step : ∀ {t : ℕ}, lvl (r (t + 1)) = lvl (r t) + 1 →
      lvl (r (t + 2)) = lvl (r (t + 1)) + 1 := fun {t} ht ↦ by
    rcases hadj_cases ((show t + 1 + 1 = t + 2 from Nat.add_assoc t 1 1) ▸ hrRay.2 (t + 1)) with
      h | ⟨hdown, hsub2⟩
    · exact h.1
    · have hsub1 := ((hadj_cases (hrRay.2 t)).resolve_right fun h ↦ by omega).2
      have hlv : lvl (r (t + 2)) = lvl (r t) := by omega
      have hfnEq := konigTree_down_eq (hvt_spec (r t)).2.2 (hlv ▸ (hvt_spec (r (t + 2))).2.2)
        (ht ▸ (hvt_spec (r (t + 1))).2.2.1) hsub1 hsub2
      exact absurd (hrRay.1 (Subtype.ext ((hvt_spec (r t)).2.1.trans
        (hlv ▸ hfnEq ▸ (hvt_spec (r (t + 2))).2.1.symm)))) (by omega)
  have hup_from : ∀ t₀ : ℕ, lvl (r (t₀ + 1)) = lvl (r t₀) + 1 →
      ∀ s : ℕ, lvl (r (t₀ + s + 1)) = lvl (r (t₀ + s)) + 1 ∧
        ∀ q ∈ fn (r (t₀ + s)), q ∈ fn (r (t₀ + s + 1)) := fun t₀ ht₀ s ↦
    have hs : lvl (r (t₀ + s + 1)) = lvl (r (t₀ + s)) + 1 := by
      induction s with | zero => exact ht₀ | succ _ ih => exact hup_step ih
    ⟨hs, ((hadj_cases (hrRay.2 (t₀ + s))).resolve_right fun h ↦ by omega).2⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, lvl (r (t₀ + 1)) = lvl (r t₀) + 1 := by
    by_contra! hno
    have hdown : ∀ s : ℕ, lvl (r 0) = lvl (r s) + s := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ih => have hstep := (hadj_cases (hrRay.2 s)).resolve_left fun h ↦ hno s h.1; omega
    have := hdown (lvl (r 0) + 1); omega
  have hmon : ∀ s d : ℕ, lvl (r (t₀ + s + d)) = lvl (r (t₀ + s)) + d ∧
      ∀ q ∈ fn (r (t₀ + s)), q ∈ fn (r (t₀ + s + d)) := fun s d ↦ by
    induction d with
    | zero => exact ⟨rfl, fun _ h ↦ h⟩
    | succ d ih =>
      have hst := hup_from t₀ ht₀ (s + d); rw [← Nat.add_assoc] at hst
      exact ⟨hst.1.trans (congrArg (· + 1) ih.1), fun q hq ↦ hst.2 q (ih.2 q hq)⟩
  let n₀ := natZF.{u} t₀; have hn₀M : n₀ ∈ M := hrud.natCast_toZFSet_mem t₀
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop := fun k y ↦
    ∃ t ∈ ZFSet.omega, ∃ w ∈ VT, ∃ f ∈ P, ∃ n ∈ ZFSet.omega,
      ZFSet.pair t w ∈ rf ∧ w = ZFSet.pair n f ∧ n₀ ∈ insert t t ∧ k ∈ n ∧ ZFSet.pair k y ∈ f
  have hdefRg : ZFClass.IsDef M 2 (fun xs ↦ Rg (xs 1).1 (xs 0).1) :=
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hVTM).bex htr <|
    (isDefTerm_const hPM).bex htr <| (isDefTerm_const hrud.omega_mem).bex htr <|
      (((isDefTerm_var 3).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hrfM)).and <|
      ((isDefTerm_var 2).eq ((isDefTerm_var 0).pair hM (isDefTerm_var 1))).and <|
      ((isDefTerm_const hn₀M).mem ((isDefTerm_var 3).succ hM)).and <|
      ((isDefTerm_var 5).mem (isDefTerm_var 0)).and
      (((isDefTerm_var 5).pair hM (isDefTerm_var 4)).mem (isDefTerm_var 1))
  let g := (ZFSet.omega.prod U').sep
    (fun p ↦ ∃ k ∈ ZFSet.omega, ∃ y ∈ U', p = ZFSet.pair k y ∧ Rg k y)
  have hgM : g ∈ M := sep_graph_mem hM hrud.omega_mem hU'M hdefRg
  refine ⟨g, hgM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun k hk ↦ ?_⟩, fun i hi A y hiA hiy ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hk
    let t := t₀ + (m + 1)
    have hlv_ge : m < lvl (r t) := by
      have hm1 := (hmon 0 (m + 1)).1; simp only [Nat.add_zero] at hm1; dsimp only [t]; omega
    obtain ⟨y, hmy, _⟩ := (hvt_spec (r t)).2.2.1.2 (natZF m) (mem_natZF_iff.mpr hlv_ge)
    have hyU' : y ∈ U' := (ZFSet.pair_mem_prod.mp ((hvt_spec (r t)).2.2.1.1 hmy)).2
    have hRg_y : Rg (natZF m) y :=
      ⟨natZF t, natZF_mem_omega t, (r t).1, (r t).2, fn (r t), (hvt_spec (r t)).1,
        natZF (lvl (r t)), natZF_mem_omega _, hrf_mem t, (hvt_spec (r t)).2.1,
        mem_insert_natZF_iff.mpr (by omega), mem_natZF_iff.mpr hlv_ge, hmy⟩
    refine ⟨y, (mem_sep_pair_iff (R := Rg) (natZF_mem_omega m) hyU').mpr hRg_y, fun y' hy' ↦ ?_⟩
    have hy'U' := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hy').1).2
    obtain ⟨t', ht'ω, w', _, f', _, n', hn'ω, htw', hw', ht₀', hmn', hmy'⟩ :=
      (mem_sep_pair_iff (R := Rg) (natZF_mem_omega m) hy'U').mp hy'
    obtain ⟨m', rfl⟩ := mem_omega_iff_natZF.mp ht'ω
    obtain ⟨l', rfl⟩ := mem_omega_iff_natZF.mp hn'ω
    obtain ⟨hlEq, hfEq⟩ := hvt_eq ((hrf_eq htw').symm.trans hw')
    have ht₀_le : t₀ ≤ m' := mem_insert_natZF_iff.mp ht₀'
    rcases le_total t m' with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact ((hvt_spec (r m')).2.2.1.2 (natZF m) (hlEq ▸ hmn')).unique (hfEq ▸ hmy')
        ((by omega : t₀ + (m + 1) + d = m') ▸ (hmon (m + 1) d).2 (ZFSet.pair (natZF m) y) hmy)
    · obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le ht₀_le
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      exact ((hvt_spec (r t)).2.2.1.2 (natZF m) (mem_natZF_iff.mpr hlv_ge)).unique
        ((by omega : t₀ + s' + d = t) ▸ (hmon s' d).2 (ZFSet.pair (natZF m) y')
          (hs' ▸ hfEq ▸ hmy')) hmy
  · have hyU' := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hiy).1).2
    obtain ⟨_, _, w, hwVT, f, _, n, _, _, hw, _, hin, hiyf⟩ :=
      (mem_sep_pair_iff (R := Rg) hi hyU').mp hiy
    exact (hVT_iff.mp (hw ▸ hwVT)).2.2.2 i hin A (mem_zfRange.mpr ⟨i, hiA⟩) hiA y hyU' hiyf

/-- Equivalence between König's lemma and $\mathsf{AC}_{\mathrm{fin}}^\omega$ in `M`. -/
theorem satisfiesKonigRayChoice_iff_satisfiesCountableACFin (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesCountableACFin M :=
  ⟨konig_implies_satisfiesCountableACFin hM, satisfiesCountableACFin_implies_konig hM⟩

attribute [nolint defsWithUnderscore] HasZFWalkLen bfsLayer

end Papers.arxiv_2309_06116
