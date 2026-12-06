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

public import Papers.arxiv_2309_06116.KonigLemma
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Section 4: Fiberwise-Injective Color Elimination and the Graphs $G_1$ and $H_1$

Choice-free $\mathsf{ZF}$ fiberwise-injective color-elimination infrastructure, definitions of
$G_1(\mathcal{A}, T)$ and $H_1(\mathcal{A}, T)$ (Definition 4.1), and cross-edge block families
without partial choice, from Section 4 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh,
*"Distinguishing colorings, proper colorings, and covering properties without the Axiom of
Choice"* (`arXiv:2309.06116`), proved in an arbitrary transitive $\mathsf{ZF}$ model under
standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U fam T T_fn C f : ZFSet.{u}} {k : ℕ}
/-! ### 0. Internal Definability Combinators and Choice-Free Helpers -/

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
private lemma mem_omega_of_mem_mem_omega {m k : ZFSet.{u}}
    (hm : m ∈ ZFSet.omega.{u}) (hk : k ∈ m) : k ∈ ZFSet.omega.{u} := by
  obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hm
  obtain ⟨l, hlt, hl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  obtain ⟨r, rfl⟩ := Ordinal.lt_omega0.mp (hlt.trans (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
  exact hl ▸ natZF_mem_omega r

private lemma upair_comm (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]

private lemma upair_eq_iff {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp

private lemma mem_upair_iff {z a b : ZFSet.{u}} :
    z ∈ ({a, b} : ZFSet.{u}) ↔ z = a ∨ z = b := by
  rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private lemma omega_infinite : Infinite ↥ZFSet.omega.{u} :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨natZF n, natZF_mem_omega n⟩ : ↥ZFSet.omega.{u}))
    fun _ _ h ↦ natZF_injective (congrArg Subtype.val h)

/-- Every transitive $\mathsf{ZF}$ model `M` contains the set of even natural numbers in
$\omega$. -/
theorem exists_evenOmega_mem (hM : M.IsZFModel) :
    ∃ Eω ∈ M, ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ Eω ↔ Even n := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Pω := ZFSet.omega.{u}.powerset.sep (· ∈ M)
  have hPωM : Pω ∈ M := hM.satisfiesPowerset _ hrud.omega_mem
  let Eω := ZFSet.omega.{u}.sep fun k ↦ ∃ S ∈ Pω,
    (∅ : ZFSet.{u}) ∈ S ∧ (∀ j ∈ k, j ∈ S ↔ insert j j ∉ S) ∧ k ∈ S
  have hEωM : Eω ∈ M := sep_mem_of_isDef hM hrud.omega_mem <|
    (isDefTerm_const hPωM).bex htr <|
      ((isDefTerm_const hrud.empty_mem).mem (isDefTerm_var 0)).and <|
      ((isDefTerm_var 1).ball htr
        (((isDefTerm_var 0).mem (isDefTerm_var 1)).iff
          (((isDefTerm_var 0).succ hM).mem (isDefTerm_var 1)).not)).and
      ((isDefTerm_var 1).mem (isDefTerm_var 0))
  have hexS : ∀ n : ℕ, ∃ S ∈ Pω, S ⊆ natZF (n + 1) ∧ (∅ : ZFSet.{u}) ∈ S ∧
      (∀ j ∈ natZF.{u} n, j ∈ S ↔ insert j j ∉ S) ∧
      ∀ m ≤ n, (natZF.{u} m ∈ S ↔ Even m) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨{∅}, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦
          ZFSet.mem_singleton.mp hz ▸ (natZF_zero ▸ natZF_mem_omega 0),
          hrud.singleton_mem hrud.empty_mem⟩,
        fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ natZF_zero ▸ mem_natZF_iff.mpr Nat.one_pos,
        ZFSet.mem_singleton.mpr rfl, fun j hj ↦ (ZFSet.notMem_empty j (natZF_zero ▸ hj)).elim,
        fun m hm ↦ ?_⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simp [natZF_zero]
    | succ n ih =>
      obtain ⟨S, hSP, hSsub_n, h0S, hstep, hev⟩ := ih
      have hSM := (ZFSet.mem_sep.mp hSP).2
      have hSsub := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hSP).1
      have hsub_succ : ∀ z, z ∈ natZF.{u} (n + 1) → z ∈ natZF.{u} (n + 2) := fun z hz ↦ by
        obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
          (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 1)) hz)
        exact mem_natZF_iff.mpr (Nat.lt_succ_of_lt (mem_natZF_iff.mp hz))
      by_cases hEv : Even (n + 1)
      · let S' := insert (natZF.{u} (n + 1)) S
        have hS'M : S' ∈ M := hrud.insert_mem (hrud.natCast_toZFSet_mem (n + 1)) hSM
        have hS'P : S' ∈ Pω := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦
          (ZFSet.mem_insert_iff.mp hz).elim (· ▸ natZF_mem_omega (n + 1)) (fun h ↦ hSsub h), hS'M⟩
        have hlt_n1 : ∀ m ≤ n, natZF.{u} (n + 1) ≠ natZF m := fun m hm h ↦ by
          have := natZF_injective h; omega
        refine ⟨S', hS'P, fun z hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
            (· ▸ mem_natZF_iff.mpr (Nat.lt_succ_self _)) (fun h ↦ hsub_succ _ (hSsub_n h)),
          ZFSet.mem_insert_of_mem _ h0S, fun j hj ↦ ?_, fun m hm ↦ ?_⟩
        · obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
            (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 1)) hj)
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_natZF_iff.mp hj)
          rcases Nat.lt_or_eq_of_le hmn with hlt | hmEq
          · have h1 : natZF.{u} m ∈ S' ↔ natZF m ∈ S := by
              simp [S', ZFSet.mem_insert_iff, (hlt_n1 m hmn).symm]
            have h2 : insert (natZF.{u} m) (natZF m) ∈ S' ↔
                insert (natZF.{u} m) (natZF m) ∈ S := by
              rw [insert_natZF]; simp [S', ZFSet.mem_insert_iff,
                show natZF.{u} (m + 1) ≠ natZF (n + 1) from fun h ↦ by
                  have := natZF_injective h; omega]
            rw [h1, h2]; exact hstep (natZF m) (mem_natZF_iff.mpr hlt)
          · subst hmEq
            have hnotOdd : ¬ Even m := by rw [Nat.even_add_one] at hEv; simpa using hEv
            have hnS : natZF.{u} m ∉ S := fun h ↦ hnotOdd ((hev m le_rfl).mp h)
            have hnS' : natZF.{u} m ∉ S' := fun h ↦ (ZFSet.mem_insert_iff.mp h).elim
              (fun hEq ↦ hlt_n1 m le_rfl hEq.symm) hnS
            have hn1S' : insert (natZF.{u} m) (natZF m) ∈ S' := by
              rw [insert_natZF]; exact ZFSet.mem_insert _ _
            simp [hnS', hn1S']
        · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
          · simp [S', ZFSet.mem_insert_iff, (hlt_n1 m (Nat.lt_succ_iff.mp hlt)).symm,
              hev m (Nat.lt_succ_iff.mp hlt)]
          · simp [S', ZFSet.mem_insert_iff, hEv]
      · have hn1_nS : natZF.{u} (n + 1) ∉ S := fun h ↦
          Nat.lt_irrefl (n + 1) (mem_natZF_iff.mp (hSsub_n h))
        refine ⟨S, hSP, fun _ h ↦ hsub_succ _ (hSsub_n h), h0S, fun j hj ↦ ?_, fun m hm ↦ ?_⟩
        · obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp
            (mem_omega_of_mem_mem_omega (natZF_mem_omega (n + 1)) hj)
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_natZF_iff.mp hj)
          rcases Nat.lt_or_eq_of_le hmn with hlt | hmEq
          · exact hstep (natZF m) (mem_natZF_iff.mpr hlt)
          · subst hmEq
            have hEvn : Even m := by rw [Nat.even_add_one] at hEv; simpa using hEv
            rw [insert_natZF]
            exact iff_of_true ((hev m le_rfl).mpr hEvn) hn1_nS
        · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
          · exact hev m (Nat.lt_succ_iff.mp hlt)
          · exact iff_of_false hn1_nS hEv
  refine ⟨Eω, hEωM, fun n ↦ ⟨fun hn ↦ ?_, fun hEv ↦ ?_⟩⟩
  · obtain ⟨S, _, h0S, hstep, hnS⟩ := (ZFSet.mem_sep.mp hn).2
    have hall : ∀ m ≤ n, (natZF.{u} m ∈ S ↔ Even m) := fun m ↦ by
      induction m with
      | zero => intro _; simpa [natZF_zero] using h0S
      | succ m ihm =>
        intro hm1; have hmn : m < n := Nat.lt_of_succ_le hm1
        have hs := hstep (natZF m) (mem_natZF_iff.mpr hmn)
        rw [insert_natZF] at hs
        have hmS := ihm hmn.le
        rw [Nat.even_add_one]
        exact ⟨fun h1 hm ↦ (hs.mp (hmS.mpr hm)) h1,
          fun hnEv ↦ by_contra fun hnot ↦ hnEv (hmS.mp (hs.mpr hnot))⟩
    exact (hall n le_rfl).mp hnS
  · obtain ⟨S, hSP, _, h0S, hstep, hev⟩ := hexS n
    exact ZFSet.mem_sep.mpr ⟨natZF_mem_omega n, S, hSP, h0S, hstep, (hev n le_rfl).mpr hEv⟩

private lemma hasPartialChoiceFunc_of_indexed (hM : M.IsZFModel) {U fam J g : ZFSet.{u}}
    (hfamM : fam ∈ M) (hJM : J ∈ M) (hJω : J ⊆ ZFSet.omega) (hJInf : Infinite ↥J)
    (hgM : g ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hg : ZFSet.IsFunc J (zfRange fam).sUnion g)
    (hgmem : ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A) :
    HasPartialChoiceFunc M (zfRange fam) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let y := Rng.sep fun A ↦ ∃ i ∈ J, ZFSet.pair i A ∈ fam
  have hyM : y ∈ M := sep_mem_of_isDef hM hRM <| (isDefTerm_const hJM).bex htr <|
    ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hfamM)
  have hyR : y ⊆ Rng := ZFSet.sep_subset
  have hyInf : Infinite ↥y := by
    have _ : Infinite ↥J := hJInf
    refine Infinite.of_injective (fun j : ↥J ↦
        let hA := hfam.2 j.1 (hJω j.2)
        ⟨Classical.choose hA, ZFSet.mem_sep.mpr
          ⟨mem_zfRange.mpr ⟨j.1, (Classical.choose_spec hA).1⟩,
            j.1, j.2, (Classical.choose_spec hA).1⟩⟩) fun j₁ j₂ h ↦ Subtype.ext ?_
    have h1 := (Classical.choose_spec (hfam.2 j₁.1 (hJω j₁.2))).1
    have h2 := (Classical.choose_spec (hfam.2 j₂.1 (hJω j₂.2))).1
    have hEq : Classical.choose (hfam.2 j₁.1 (hJω j₁.2)) =
        Classical.choose (hfam.2 j₂.1 (hJω j₂.2)) := congrArg Subtype.val h
    by_contra hjne
    have h0 := hdisj j₁.1 (hJω j₁.2) j₂.1 (hJω j₂.2) hjne _ _ h1 (hEq ▸ h2)
    have hii : Classical.choose (hfam.2 j₁.1 (hJω j₁.2)) ∩
        Classical.choose (hfam.2 j₁.1 (hJω j₁.2)) =
        Classical.choose (hfam.2 j₁.1 (hJω j₁.2)) := by ext z; simp
    exact hne j₁.1 (hJω j₁.2) _ h1 (hii ▸ h0)
  let UY := y.sUnion; have hUYM : UY ∈ M := hrud.sUnion_mem hyM
  let Rc : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun A z ↦ ∃ i ∈ J, ZFSet.pair i A ∈ fam ∧ ZFSet.pair i z ∈ g
  let c := (y.prod UY).sep (fun p ↦ ∃ A ∈ y, ∃ z ∈ UY, p = ZFSet.pair A z ∧ Rc A z)
  have hcM : c ∈ M := sep_graph_mem hM hyM hUYM (R := Rc) <| (isDefTerm_const hJM).bex htr <|
    (((isDefTerm_var 0).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hfamM)).and
      (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hgM))
  refine hasPartialChoiceFunc_iff.mpr ⟨y, hyM, hyR, hyInf,
    hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun A hA ↦ ?_⟩,
      fun A hA z hAz ↦ ?_⟩⟩
  · obtain ⟨_, i, hiJ, hiA⟩ := ZFSet.mem_sep.mp hA; obtain ⟨z, hiz, _⟩ := hg.2 i hiJ
    have hzA := hgmem i hiJ A z hiA hiz
    have hzU : z ∈ UY := ZFSet.mem_sUnion.mpr ⟨A, hA, hzA⟩
    refine ⟨z, (mem_sep_pair_iff (R := Rc) hA hzU).mpr ⟨i, hiJ, hiA, hiz⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨i', hi'J, hi'A, hi'z'⟩ := (mem_sep_pair_iff (R := Rc) hA
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'
    have hii' : i' = i := by
      by_contra hne_i
      have h0 := hdisj i' (hJω hi'J) i (hJω hiJ) hne_i A A hi'A hiA
      have hii : A ∩ A = A := by ext w; simp
      exact hne i (hJω hiJ) A hiA (hii ▸ h0)
    exact (hg.2 i hiJ).unique (hii' ▸ hi'z') hiz
  · obtain ⟨i, hiJ, hiA, hiz⟩ := (mem_sep_pair_iff (R := Rc) hA
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hAz).1).2).mp hAz
    exact hgmem i hiJ A z hiA hiz

private lemma indexed_partial_choice_of_hasPartialChoiceFunc_local (hM : M.IsZFModel)
    {U fam : ZFSet.{u}} (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hp : HasPartialChoiceFunc M (zfRange fam)) :
    ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
      ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
        ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨y, hyM, hyR, hyInf, hc⟩ := hasPartialChoiceFunc_iff.mp hp
  obtain ⟨c, hcM, hcfn, hcmem⟩ := hasChoiceFunc_iff.mp hc
  let J := ZFSet.omega.sep (fun i ↦ ∃ A ∈ y, ZFSet.pair i A ∈ fam)
  have hJM : J ∈ M := sep_mem_of_isDef hM hrud.omega_mem <| (isDefTerm_const hyM).bex htr <|
    ((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)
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
  refine ⟨J, hJM, ZFSet.sep_subset, hJInf, g, hgM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1,
      fun i hi ↦ ?_⟩, fun i hi A z hiA hiz ↦ ?_⟩
  · obtain ⟨A, hAy, hiA⟩ := (ZFSet.mem_sep.mp hi).2; obtain ⟨z, hAz, _⟩ := hcfn.2 A hAy
    have hzU' : z ∈ U' := ZFSet.mem_sUnion.mpr ⟨A, hyR hAy, hcmem A hAy z hAz⟩
    refine ⟨z, (mem_sep_pair_iff (R := Rg) hi hzU').mpr ⟨A, hAy, hiA, hAz⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨A', hA'y, hiA', hA'z'⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'
    exact (hcfn.2 A hAy).unique (((hfam.2 i (ZFSet.sep_subset hi)).unique hiA' hiA) ▸ hA'z') hAz
  · obtain ⟨A', hA'y, hiA', hA'z⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hiz).1).2).mp hiz
    exact ((hfam.2 i (ZFSet.sep_subset hi)).unique hiA' hiA) ▸ hcmem A' hA'y z hA'z

/-- If $\mathsf{AC}_{\mathrm{fin}}^\omega$ fails in `M`, then `M` contains a disjoint
$\omega$-indexed family of nonempty finite sets admitting no partial choice function in `M`. -/
theorem exists_disjoint_omega_family_not_hasPartialChoiceFunc (hM : M.IsZFModel)
    (hno : ¬ SatisfiesCountableACFin M) :
    ∃ fam ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam) fam ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) ∧
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) ∧
      ¬ HasPartialChoiceFunc M (zfRange fam) := by
  by_contra hnot
  refine hno ((satisfiesCountableACFin_iff_satisfiesPartialCountableACFin hM).mpr
    ((satisfiesPartialCountableACFin_iff_forall_disjoint_omega_family hM).mpr
      fun _ fam hfamM hfam hne hfin hdisj ↦ ?_))
  have hp : HasPartialChoiceFunc M (zfRange fam) := by
    by_contra hp
    exact hnot ⟨fam, hfamM, isFunc_zfRange_of_isFunc hfam, hne, hfin, hdisj, hp⟩
  exact indexed_partial_choice_of_hasPartialChoiceFunc_local hM hfamM hfam hp

/-- If $\mathsf{AC}_{\mathrm{fin}}^\omega$ fails in `M`, then for every `k ≥ 2`, `M` contains a
disjoint $\omega$-indexed family of nonempty finite sets of size divisible by `k` admitting no
partial choice function in `M`. -/
theorem exists_disjoint_omega_k_mul_family_not_hasPartialChoiceFunc (hM : M.IsZFModel)
    (hk : 2 ≤ k) (hno : ¬ SatisfiesCountableACFin M) :
    ∃ fam ∈ M, ZFSet.IsFunc ZFSet.omega (zfRange fam) fam ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) ∧
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A ∧ k ∣ Nat.card ↥A) ∧
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) ∧
      ¬ HasPartialChoiceFunc M (zfRange fam) := by
  by_contra hnot
  refine hno ((satisfiesPartialCountableACKMulFin_iff_satisfiesCountableACFin hM hk).mp
    ((satisfiesPartialCountableACKMulFin_iff_forall_disjoint_omega_family hM k).mpr
      fun _ fam hfamM hfam hne hfin hdisj ↦ ?_))
  have hp : HasPartialChoiceFunc M (zfRange fam) := by
    by_contra hp
    exact hnot ⟨fam, hfamM, isFunc_zfRange_of_isFunc hfam, hne, hfin, hdisj, hp⟩
  exact indexed_partial_choice_of_hasPartialChoiceFunc_local hM hfamM hfam hp

/-- Restriction of a ZFC function/relation `f` to domain subset `X`. -/
def restrictFunc (X f : ZFSet.{u}) : ZFSet.{u} :=
  f.sep fun p ↦ ∃ x ∈ X, ∃ y ∈ f.sUnion.sUnion, p = ZFSet.pair x y

theorem restrictFunc_def (X f : ZFSet.{u}) : restrictFunc X f =
    f.sep fun p ↦ ∃ x ∈ X, ∃ y ∈ f.sUnion.sUnion, p = ZFSet.pair x y := by rfl

@[simp, grind =] theorem pair_mem_restrictFunc_iff {X f x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ restrictFunc X f ↔ x ∈ X ∧ ZFSet.pair x y ∈ f := by
  rw [restrictFunc_def, ZFSet.mem_sep]
  refine ⟨fun ⟨hp, a, ha, b, _, hEq⟩ ↦ ?_, fun ⟨hx, hp⟩ ↦
    ⟨hp, x, hx, y, ZFSet.right_mem_sUnion_sUnion hp, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
  exact ⟨ha, hp⟩

theorem restrictFunc_mem (hM : M.IsZFModel) {X : ZFSet.{u}} (hXM : X ∈ M) (hfM : f ∈ M) :
    restrictFunc X f ∈ M := by
  let hrud := hM.isRudimentaryClosed; let htr := hM.isTransitiveClass
  rw [restrictFunc_def]
  exact sep_mem_of_isDef hM hfM <| (isDefTerm_const hXM).bex htr <|
    (isDefTerm_const (hrud.sUnion_mem (hrud.sUnion_mem hfM))).bex htr <|
      (isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))

theorem isFunc_restrictFunc {D C f X : ZFSet.{u}} (hf : ZFSet.IsFunc D C f) (hXD : X ⊆ D) :
    ZFSet.IsFunc X C (restrictFunc X f) := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, a, ha, b, _, rfl⟩ := ZFSet.mem_sep.mp (restrictFunc_def X f ▸ hp)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.pair_mem_prod.mp (hf.1 (ZFSet.mem_sep.mp hp).1)).2⟩
  · obtain ⟨y, hxy, huniq⟩ := hf.2 x (hXD hx)
    exact ⟨y, pair_mem_restrictFunc_iff.mpr ⟨hx, hxy⟩,
      fun y' hy' ↦ huniq y' (pair_mem_restrictFunc_iff.mp hy').2⟩

theorem mem_zfRange_restrictFunc_iff {X f c : ZFSet.{u}} :
    c ∈ zfRange (restrictFunc X f) ↔ ∃ x ∈ X, ZFSet.pair x c ∈ f := by
  simp only [mem_zfRange, pair_mem_restrictFunc_iff]

/-! ### 1. Shared Fiberwise-Injective Color-Elimination Infrastructure -/

/-- For each color `c`, the set of family indices `i ∈ ω` whose block `A_i` contains a vertex
colored `c` by a fiberwise-injective map `f` must be finite, otherwise `f⁻¹(c)` yields a partial
choice function on `fam`. -/
theorem fiberwise_inj_index_finite (hM : M.IsZFModel) {c : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hfM : f ∈ M) (hcM : c ∈ M)
    (hinj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ d, ZFSet.pair x d ∈ f → ¬ ZFSet.pair y d ∈ f) :
    Finite ↥(ZFSet.omega.sep fun i ↦
      ∃ A, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c ∈ f) := by
  by_contra hnot
  have hinf : Infinite ↥(ZFSet.omega.sep fun i ↦
      ∃ A, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c ∈ f) :=
    not_finite_iff_infinite.mp hnot
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let X := Rng.sUnion; have hXM : X ∈ M := hrud.sUnion_mem hRM
  let I := ZFSet.omega.sep fun i ↦ ∃ A, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c ∈ f
  have hIEq : I = ZFSet.omega.sep fun i ↦
      ∃ A ∈ Rng, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c ∈ f := by
    ext i; simp only [I, ZFSet.mem_sep]
    exact and_congr_right fun _ ↦ ⟨fun ⟨A, hiA, h⟩ ↦ ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hiA, h⟩,
      fun ⟨A, _, hiA, h⟩ ↦ ⟨A, hiA, h⟩⟩
  have hIM : I ∈ M := by
    rw [hIEq]
    exact sep_mem_of_isDef hM hrud.omega_mem <| (isDefTerm_const hRM).bex htr <|
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
        (isDefTerm_var 0).bex htr <|
          ((isDefTerm_var 0).pair hM (isDefTerm_const hcM)).mem (isDefTerm_const hfM)
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun i x ↦ ∃ A ∈ Rng, ZFSet.pair i A ∈ fam ∧ x ∈ A ∧ ZFSet.pair x c ∈ f
  let g := (I.prod X).sep (fun p ↦ ∃ i ∈ I, ∃ x ∈ X, p = ZFSet.pair i x ∧ Rg i x)
  have hgM : g ∈ M := sep_graph_mem hM hIM hXM (R := Rg) <| (isDefTerm_const hRM).bex htr <|
    (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
    ((isDefTerm_var 1).mem (isDefTerm_var 0)).and <|
      ((isDefTerm_var 1).pair hM (isDefTerm_const hcM)).mem (isDefTerm_const hfM)
  refine hno (hasPartialChoiceFunc_of_indexed hM hfamM hIM ZFSet.sep_subset hinf hgM hfam
    hne hdisj ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun i hi ↦ ?_⟩ fun i hi A x hiA hix ↦ ?_)
  · obtain ⟨hiω, A, hiA, x, hxA, hxc⟩ := ZFSet.mem_sep.mp hi
    have hAR : A ∈ Rng := mem_zfRange.mpr ⟨i, hiA⟩
    have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩
    refine ⟨x, (mem_sep_pair_iff (R := Rg) hi hxX).mpr ⟨A, hAR, hiA, hxA, hxc⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨A', _, hiA', hx'A', hx'c⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hx').1).2).mp hx'
    have hAEq : A' = A := (hfam.2 i hiω).unique hiA' hiA
    by_contra hne_x
    exact hinj i hiω A hiA x' (hAEq ▸ hx'A') x hxA hne_x c hx'c hxc
  · obtain ⟨A', _, hiA', hxA', _⟩ := (mem_sep_pair_iff (R := Rg) hi
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hix).1).2).mp hix
    exact ((hfam.2 i (ZFSet.sep_subset hi)).unique hiA' hiA) ▸ hxA'

/-- The image `zfRange f` of any fiberwise-injective map `f` on a disjoint
nonempty finite family without partial choice is infinite. -/
theorem fiberwise_inj_image_infinite (hM : M.IsZFModel) {U fam C f : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hCM : C ∈ M) (hfM : f ∈ M) (hf : ZFSet.IsFunc (zfRange fam).sUnion C f)
    (hinj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ f → ¬ ZFSet.pair y c ∈ f) :
    Infinite ↥(zfRange f) := by
  by_contra hnot
  have hfinR : Finite ↥(zfRange f) := not_infinite_iff_finite.mp hnot
  let htr := hM.isTransitiveClass
  let Ic : ↥(zfRange f) → ZFSet.{u} := fun c ↦
    ZFSet.omega.sep fun i ↦ ∃ A, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c.1 ∈ f
  have hfinIc : ∀ c : ↥(zfRange f), Finite ↥(Ic c) := fun c ↦ by
    have hcC : c.1 ∈ C := zfRange_subset_of_isFunc hf c.2
    exact fiberwise_inj_index_finite hM hfamM hfam hne hdisj hno hfM
      (htr.mem_of_mem hCM hcC) hinj
  let X := (zfRange fam).sUnion
  have hx_info : ∀ x : ↥X, ∃ c : ↥(zfRange f), ∃ i : ↥(Ic c),
      ZFSet.pair x.1 c.1 ∈ f ∧ ∃ A, ZFSet.pair i.1 A ∈ fam ∧ x.1 ∈ A := fun x ↦ by
    obtain ⟨A, hAR, hxA⟩ := ZFSet.mem_sUnion.mp x.2
    obtain ⟨i, hiA⟩ := mem_zfRange.mp hAR
    have hiω : i ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1
    obtain ⟨c, hxc, _⟩ := hf.2 x.1 x.2
    have hcR : c ∈ zfRange f := mem_zfRange.mpr ⟨x.1, hxc⟩
    exact ⟨⟨c, hcR⟩, ⟨i, ZFSet.mem_sep.mpr ⟨hiω, A, hiA, x.1, hxA, hxc⟩⟩, hxc, A, hiA, hxA⟩
  let toSig : ↥X → Σ c : ↥(zfRange f), ↥(Ic c) :=
    fun x ↦ ⟨Classical.choose (hx_info x), Classical.choose (Classical.choose_spec (hx_info x))⟩
  have hinjSig : Function.Injective toSig := fun x₁ x₂ h ↦ Subtype.ext <| by
    have hsp₁ := Classical.choose_spec (Classical.choose_spec (hx_info x₁))
    have hsp₂ := Classical.choose_spec (Classical.choose_spec (hx_info x₂))
    obtain ⟨hxc₁, A₁, hiA₁, hxA₁⟩ := hsp₁; obtain ⟨hxc₂, A₂, hiA₂, hxA₂⟩ := hsp₂
    have hcEq : (toSig x₁).1.1 = (toSig x₂).1.1 := congrArg (fun q ↦ q.1.1) h
    have hiEq : (toSig x₁).2.1 = (toSig x₂).2.1 := congrArg (fun q ↦ q.2.1) h
    have hiω := (ZFSet.pair_mem_prod.mp (hfam.1 hiA₁)).1
    have hAEq : A₂ = A₁ := (hfam.2 _ hiω).unique (hiEq ▸ hiA₂) hiA₁
    by_contra hne_x
    exact hinj _ hiω A₁ hiA₁ x₁.1 hxA₁ x₂.1 (hAEq ▸ hxA₂) hne_x _ hxc₁ (hcEq ▸ hxc₂)
  have hfinX : Finite ↥X := Finite.of_injective toSig hinjSig
  let pick : ↥ZFSet.omega.{u} → ↥X := fun i ↦
    let hA := hfam.2 i.1 i.2
    let A := Classical.choose hA
    let hiA := (Classical.choose_spec hA).1
    let hex := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne i.1 i.2 A hiA)
    ⟨Classical.choose hex, ZFSet.mem_sUnion.mpr
      ⟨A, mem_zfRange.mpr ⟨i.1, hiA⟩, Classical.choose_spec hex⟩⟩
  have hinjPick : Function.Injective pick := fun i₁ i₂ h ↦ Subtype.ext <| by
    by_contra hne_i
    have h1 := (Classical.choose_spec (hfam.2 i₁.1 i₁.2)).1
    have h2 := (Classical.choose_spec (hfam.2 i₂.1 i₂.2)).1
    have hx₁ := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty _).resolve_left (hne i₁.1 i₁.2 _ h1))
    have hx₂ := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty _).resolve_left (hne i₂.1 i₂.2 _ h2))
    exact ZFSet.notMem_empty (pick i₁).1 (hdisj i₁.1 i₁.2 i₂.1 i₂.2 hne_i _ _ h1 h2 ▸
      ZFSet.mem_inter.mpr ⟨hx₁, (congrArg Subtype.val h : (pick i₁).1 = (pick i₂).1) ▸ hx₂⟩)
  have _ : Infinite ↥ZFSet.omega.{u} := omega_infinite
  exact (Infinite.of_injective pick hinjPick).not_finite hfinX

/-- The image `zfRange f` of any fiberwise-injective map `f` on a disjoint
nonempty finite family without partial choice is Dedekind-finite inside `M`. -/
theorem fiberwise_inj_image_dedekindFinite (hM : M.IsZFModel) {U fam C f : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hfM : f ∈ M) (hf : ZFSet.IsFunc (zfRange fam).sUnion C f)
    (hinj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ f → ¬ ZFSet.pair y c ∈ f) :
    IsZFDedekindFinite M (zfRange f) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hdedX : IsZFDedekindFinite M (zfRange fam).sUnion :=
    isZFDedekindFinite_zfRange_sUnion_of_not_hasPartialChoiceFunc hM hfamM hfam hfin hno
  rw [isZFDedekindFinite_iff]; intro hle
  obtain ⟨e, heM, he⟩ := cardLE_iff.mp hle
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let X := Rng.sUnion; have hXM : X ∈ M := hrud.sUnion_mem hRM
  let Rf := zfRange f; have hRfM : Rf ∈ M := zfRange_mem hM hfM
  let Rd : ZFSet.{u} → ZFSet.{u} → Prop := fun n x ↦
    ∃ c ∈ Rf, ZFSet.pair n c ∈ e ∧ ∃ m ∈ ZFSet.omega, ∃ A ∈ Rng,
      ZFSet.pair m A ∈ fam ∧ x ∈ A ∧ ZFSet.pair x c ∈ f ∧
      ∀ m' ∈ m, ∀ A' ∈ Rng, ZFSet.pair m' A' ∈ fam → ∀ x' ∈ A', ZFSet.pair x' c ∉ f
  let d := (ZFSet.omega.prod X).sep
    (fun p ↦ ∃ n ∈ ZFSet.omega, ∃ x ∈ X, p = ZFSet.pair n x ∧ Rd n x)
  have hdM : d ∈ M := sep_graph_mem hM hrud.omega_mem hXM (R := Rd) <|
    (isDefTerm_const hRfM).bex htr <|
      (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const heM)).and <|
      (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hRM).bex htr <|
        (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
        ((isDefTerm_var 3).mem (isDefTerm_var 0)).and <|
        (((isDefTerm_var 3).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hfM)).and <|
        (isDefTerm_var 1).ball htr <| (isDefTerm_const hRM).ball htr <|
          (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).imp <|
            (isDefTerm_var 0).ball htr <|
              (((isDefTerm_var 0).pair hM (isDefTerm_var 5)).mem (isDefTerm_const hfM)).not
  refine isZFDedekindFinite_iff.mp hdedX (cardLE_iff.mpr ⟨d, hdM,
    ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun n hn ↦ ?_⟩, fun n₁ hn₁ n₂ hn₂ x h₁ h₂ ↦ ?_⟩)
  · obtain ⟨c, hnc, _⟩ := he.1.2 n hn
    have hcRf : c ∈ Rf := (ZFSet.pair_mem_prod.mp (he.1.1 hnc)).2
    obtain ⟨x_ex, hxc_ex⟩ := mem_zfRange.mp hcRf
    obtain ⟨A_ex, hAR_ex, hxA_ex⟩ := ZFSet.mem_sUnion.mp (ZFSet.pair_mem_prod.mp (hf.1 hxc_ex)).1
    obtain ⟨m_ex, hm_ex⟩ := mem_zfRange.mp hAR_ex
    obtain ⟨k_ex, rfl⟩ := mem_omega_iff_natZF.mp (ZFSet.pair_mem_prod.mp (hfam.1 hm_ex)).1
    classical
    have hex : ∃ m : ℕ, ∃ A ∈ Rng, ZFSet.pair (natZF m) A ∈ fam ∧
        ∃ x ∈ A, ZFSet.pair x c ∈ f := ⟨k_ex, A_ex, hAR_ex, hm_ex, x_ex, hxA_ex, hxc_ex⟩
    let m₀ := Nat.find hex
    obtain ⟨A₀, hA₀R, hm₀A₀, x₀, hx₀A₀, hx₀c⟩ := Nat.find_spec hex
    have hx₀X : x₀ ∈ X := ZFSet.mem_sUnion.mpr ⟨A₀, hA₀R, hx₀A₀⟩
    have hmin₀ : ∀ m' ∈ natZF.{u} m₀, ∀ A' ∈ Rng, ZFSet.pair m' A' ∈ fam →
        ∀ x' ∈ A', ZFSet.pair x' c ∉ f := fun m' hm' A' hA'R hm'A' x' hx'A' hx'c ↦ by
      obtain ⟨j', rfl⟩ := mem_omega_iff_natZF.mp
        (mem_omega_of_mem_mem_omega (natZF_mem_omega m₀) hm')
      exact Nat.find_min hex (mem_natZF_iff.mp hm') ⟨A', hA'R, hm'A', x', hx'A', hx'c⟩
    refine ⟨x₀, (mem_sep_pair_iff (R := Rd) hn hx₀X).mpr
        ⟨c, hcRf, hnc, natZF m₀, natZF_mem_omega m₀, A₀, hA₀R, hm₀A₀, hx₀A₀, hx₀c, hmin₀⟩,
      fun x' hx' ↦ ?_⟩
    obtain ⟨c', _, hnc', m', hm'ω, A', _, hm'A', hx'A', hx'c', hmin'⟩ :=
      (mem_sep_pair_iff (R := Rd) hn
        (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hx').1).2).mp hx'
    have hcEq : c' = c := (he.1.2 n hn).unique hnc' hnc
    subst hcEq
    obtain ⟨m₁, rfl⟩ := mem_omega_iff_natZF.mp hm'ω
    have hA'R : A' ∈ Rng := mem_zfRange.mpr ⟨natZF m₁, hm'A'⟩
    have hmEq : m₁ = m₀ := by
      rcases lt_trichotomy m₁ m₀ with hlt | rfl | hgt
      · exact (Nat.find_min hex hlt ⟨A', hA'R, hm'A', x', hx'A', hx'c'⟩).elim
      · rfl
      · exact (hmin' (natZF m₀) (mem_natZF_iff.mpr hgt) A₀ hA₀R hm₀A₀ x₀ hx₀A₀ hx₀c).elim
    subst hmEq
    have hAEq : A' = A₀ := (hfam.2 (natZF m₀) (natZF_mem_omega m₀)).unique hm'A' hm₀A₀
    by_contra hne_x
    exact hinj (natZF m₀) (natZF_mem_omega m₀) A₀ hm₀A₀ x' (hAEq ▸ hx'A') x₀ hx₀A₀ hne_x c'
      hx'c' hx₀c
  · obtain ⟨c₁, _, hn₁c₁, _, _, _, _, _, _, hxc₁, _⟩ := (mem_sep_pair_iff (R := Rd) hn₁
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h₁).1).2).mp h₁
    obtain ⟨c₂, _, hn₂c₂, _, _, _, _, _, _, hxc₂, _⟩ := (mem_sep_pair_iff (R := Rd) hn₂
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h₂).1).2).mp h₂
    have hcEq : c₁ = c₂ := (hf.2 x (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h₁).1).2).unique
      hxc₁ hxc₂
    exact he.2 n₁ hn₁ n₂ hn₂ c₁ hn₁c₁ (hcEq ▸ hn₂c₂)

/-- Drop one color `c₀ ∈ zfRange f` from a fiberwise-injective coloring `f : X → C` by redirecting
all `c₀`-colored elements to a single color `b₀ ∈ zfRange f \ {c₀}` avoiding every fiber already
containing `c₀`. -/
theorem fiberwise_inj_drop_one (hM : M.IsZFModel) {U fam C f c₀ : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hCM : C ∈ M) (hfM : f ∈ M) (hf : ZFSet.IsFunc (zfRange fam).sUnion C f)
    (hc₀ : c₀ ∈ zfRange f)
    (hinj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ f → ¬ ZFSet.pair y c ∈ f) :
    ∃ g ∈ M, ZFSet.IsFunc (zfRange fam).sUnion (zfRange f \ {c₀}) g ∧
      zfRange g = zfRange f \ {c₀} ∧
      ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
        ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ g → ¬ ZFSet.pair y c ∈ g := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let X := Rng.sUnion; have hXM : X ∈ M := hrud.sUnion_mem hRM
  let Rf := zfRange f; have hRfM : Rf ∈ M := zfRange_mem hM hfM
  have hc₀M : c₀ ∈ M := htr.mem_of_mem hRfM hc₀
  let I₀ := ZFSet.omega.sep fun i ↦ ∃ A, ZFSet.pair i A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c₀ ∈ f
  have hfinI₀ : Finite ↥I₀ :=
    fiberwise_inj_index_finite hM hfamM hfam hne hdisj hno hfM hc₀M hinj
  let Used : Set ↥Rf :=
    {b | b.1 = c₀ ∨ ∃ i : ↥I₀, ∃ A, ZFSet.pair i.1 A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x b.1 ∈ f}
  have hfinUsed : Used.Finite := by
    let Dom := Σ i : ↥I₀, ↥(Classical.choose (hfam.2 i.1 (ZFSet.sep_subset i.2)))
    have _ : ∀ i : ↥I₀,
        Finite ↥(Classical.choose (hfam.2 i.1 (ZFSet.sep_subset i.2))) := fun i ↦
      hfin i.1 (ZFSet.sep_subset i.2) _
        (Classical.choose_spec (hfam.2 i.1 (ZFSet.sep_subset i.2))).1
    let toRf : Dom → ↥Rf := fun p ↦
      let hiA := (Classical.choose_spec (hfam.2 p.1.1 (ZFSet.sep_subset p.1.2))).1
      let hxX : p.2.1 ∈ X := ZFSet.mem_sUnion.mpr ⟨_, mem_zfRange.mpr ⟨p.1.1, hiA⟩, p.2.2⟩
      ⟨(zfFuncToMap hf ⟨p.2.1, hxX⟩).1,
        mem_zfRange.mpr ⟨p.2.1, pair_zfFuncToMap_mem hf ⟨p.2.1, hxX⟩⟩⟩
    refine ((Set.finite_singleton (⟨c₀, hc₀⟩ : ↥Rf)).union (Set.finite_range toRf)).subset
      fun b hb ↦ ?_
    rcases hb with hb0 | ⟨i, A, hiA, x, hxA, hxb⟩
    · exact Or.inl (Subtype.ext hb0)
    · have hAEq : A = Classical.choose (hfam.2 i.1 (ZFSet.sep_subset i.2)) :=
        (hfam.2 i.1 (ZFSet.sep_subset i.2)).unique hiA
          (Classical.choose_spec (hfam.2 i.1 (ZFSet.sep_subset i.2))).1
      have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i.1, hiA⟩, hxA⟩
      exact Or.inr ⟨⟨i, ⟨x, hAEq ▸ hxA⟩⟩,
        Subtype.ext ((hf.2 x hxX).unique (pair_zfFuncToMap_mem hf ⟨x, hxX⟩) hxb)⟩
  have hinfRf : Infinite ↥Rf :=
    fiberwise_inj_image_infinite hM hfamM hfam hne hdisj hno hCM hfM hf hinj
  have hex_b₀ : ∃ b₀ : ↥Rf, b₀ ∉ Used := by
    by_contra! hall
    exact hinfRf.not_finite (Set.finite_univ_iff.mp (hfinUsed.subset fun b _ ↦ hall b))
  obtain ⟨⟨b₀, hb₀Rf⟩, hb₀Not⟩ := hex_b₀
  have hb₀ne : b₀ ≠ c₀ := fun h ↦ hb₀Not (Or.inl h)
  have hb₀Avoid : ∀ i ∈ I₀, ∀ A, ZFSet.pair i A ∈ fam → ∀ x ∈ A, ZFSet.pair x b₀ ∉ f :=
    fun i hi A hiA x hxA hxb ↦ hb₀Not (Or.inr ⟨⟨i, hi⟩, A, hiA, x, hxA, hxb⟩)
  let Rf' := Rf \ {c₀}
  have hRf'M : Rf' ∈ M := hrud.sdiff_mem hRfM (hrud.singleton_mem hc₀M)
  have hb₀M : b₀ ∈ M := htr.mem_of_mem hRfM hb₀Rf
  have hb₀Rf' : b₀ ∈ Rf' := ZFSet.mem_sdiff.mpr ⟨hb₀Rf, fun h ↦ hb₀ne (ZFSet.mem_singleton.mp h)⟩
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop := fun x c ↦
    (ZFSet.pair x c₀ ∉ f ∧ ZFSet.pair x c ∈ f) ∨ (ZFSet.pair x c₀ ∈ f ∧ c = b₀)
  let g := (X.prod Rf').sep (fun p ↦ ∃ x ∈ X, ∃ c ∈ Rf', p = ZFSet.pair x c ∧ Rg x c)
  have hgM : g ∈ M := sep_graph_mem hM hXM hRf'M (R := Rg) <|
    ((((isDefTerm_var 1).pair hM (isDefTerm_const hc₀M)).mem (isDefTerm_const hfM)).not.and
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfM))).or
    ((((isDefTerm_var 1).pair hM (isDefTerm_const hc₀M)).mem (isDefTerm_const hfM)).and
      ((isDefTerm_var 0).eq (isDefTerm_const hb₀M)))
  have hgFn : ZFSet.IsFunc X Rf' g := ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hx ↦ by
    by_cases hxc₀ : ZFSet.pair x c₀ ∈ f
    · refine ⟨b₀, (mem_sep_pair_iff (R := Rg) hx hb₀Rf').mpr (Or.inr ⟨hxc₀, rfl⟩),
        fun c' hc' ↦ ?_⟩
      rcases (mem_sep_pair_iff (R := Rg) hx
          (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hc').1).2).mp hc' with ⟨hnot, _⟩ | ⟨_, rfl⟩
      · exact (hnot hxc₀).elim
      · rfl
    · obtain ⟨c, hxc, huniq⟩ := hf.2 x hx
      have hcRf' : c ∈ Rf' := ZFSet.mem_sdiff.mpr ⟨mem_zfRange.mpr ⟨x, hxc⟩,
        fun hcEq ↦ hxc₀ (ZFSet.mem_singleton.mp hcEq ▸ hxc)⟩
      refine ⟨c, (mem_sep_pair_iff (R := Rg) hx hcRf').mpr (Or.inl ⟨hxc₀, hxc⟩), fun c' hc' ↦ ?_⟩
      rcases (mem_sep_pair_iff (R := Rg) hx
          (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hc').1).2).mp hc' with ⟨_, hxc'⟩ | ⟨hx0, _⟩
      · exact huniq c' hxc'
      · exact (hxc₀ hx0).elim⟩
  have hgRng : zfRange g = Rf' := by
    ext c; rw [mem_zfRange]; refine ⟨fun ⟨x, hx⟩ ↦ (ZFSet.pair_mem_prod.mp (hgFn.1 hx)).2, ?_⟩
    intro hc; obtain ⟨hcRf, hcn⟩ := ZFSet.mem_sdiff.mp hc
    obtain ⟨x, hxc⟩ := mem_zfRange.mp hcRf
    have hxX := (ZFSet.pair_mem_prod.mp (hf.1 hxc)).1
    have hxc₀ : ZFSet.pair x c₀ ∉ f := fun hx0 ↦
      hcn (ZFSet.mem_singleton.mpr ((hf.2 x hxX).unique hxc hx0))
    exact ⟨x, (mem_sep_pair_iff (R := Rg) hxX hc).mpr (Or.inl ⟨hxc₀, hxc⟩)⟩
  refine ⟨g, hgM, hgFn, hgRng, fun i hiω A hiA x hxA y hyA hne_xy c hxc hyc ↦ ?_⟩
  have hAR : A ∈ Rng := mem_zfRange.mpr ⟨i, hiA⟩
  have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩
  have hyX : y ∈ X := ZFSet.mem_sUnion.mpr ⟨A, hAR, hyA⟩
  rcases (mem_sep_pair_iff (R := Rg) hxX (ZFSet.pair_mem_prod.mp (hgFn.1 hxc)).2).mp hxc with
      ⟨_, hxf⟩ | ⟨hxc₀, rfl⟩ <;>
    rcases (mem_sep_pair_iff (R := Rg) hyX (ZFSet.pair_mem_prod.mp (hgFn.1 hyc)).2).mp hyc with
      ⟨_, hyf⟩ | ⟨hyc₀, hcEq⟩
  · exact hinj i hiω A hiA x hxA y hyA hne_xy c hxf hyf
  · subst hcEq; exact hb₀Avoid i (ZFSet.mem_sep.mpr ⟨hiω, A, hiA, y, hyA, hyc₀⟩) A hiA x hxA hxf
  · exact hb₀Avoid i (ZFSet.mem_sep.mpr ⟨hiω, A, hiA, x, hxA, hxc₀⟩) A hiA y hyA hyf
  · exact hinj i hiω A hiA x hxA y hyA hne_xy c₀ hxc₀ hyc₀

/-- Drop three distinct colors `c₀, c₁, c₂ ∈ zfRange f` from a fiberwise-injective map
`f : X → C`, preserving fiberwise injectivity and giving Dedekind-finite strict cardinal
inequalities below `C`. -/
theorem fiberwise_inj_drop_three (hM : M.IsZFModel) {U fam C f : ZFSet.{u}}
    (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hCM : C ∈ M) (hfM : f ∈ M) (hf : ZFSet.IsFunc (zfRange fam).sUnion C f)
    (hinj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ f → ¬ ZFSet.pair y c ∈ f) :
    ∃ c₀ ∈ zfRange f, ∃ c₁ ∈ zfRange f, ∃ c₂ ∈ zfRange f,
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      ∃ h ∈ M, ZFSet.IsFunc (zfRange fam).sUnion (zfRange f \ {c₀, c₁, c₂}) h ∧
        (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
          ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ h → ¬ ZFSet.pair y c ∈ h) ∧
        CardLT M (zfRange f \ {c₂}) C ∧
        CardLT M (zfRange f \ {c₁, c₂}) C ∧
        CardLT M (zfRange f \ {c₀, c₁, c₂}) C := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rf := zfRange f; have hRfM : Rf ∈ M := zfRange_mem hM hfM
  have hinfRf : Infinite ↥Rf :=
    fiberwise_inj_image_infinite hM hfamM hfam hne hdisj hno hCM hfM hf hinj
  let emb := Infinite.natEmbedding ↥Rf
  let c₀ := (emb 0).1; let c₁ := (emb 1).1; let c₂ := (emb 2).1
  have hc₀ : c₀ ∈ Rf := (emb 0).2
  have hc₁ : c₁ ∈ Rf := (emb 1).2
  have hc₂ : c₂ ∈ Rf := (emb 2).2
  have h01 : c₀ ≠ c₁ := fun h ↦ absurd (emb.injective (Subtype.ext h)) (by decide)
  have h02 : c₀ ≠ c₂ := fun h ↦ absurd (emb.injective (Subtype.ext h)) (by decide)
  have h12 : c₁ ≠ c₂ := fun h ↦ absurd (emb.injective (Subtype.ext h)) (by decide)
  obtain ⟨g₁, hg₁M, hg₁Fn, hg₁Rng, hg₁Inj⟩ :=
    fiberwise_inj_drop_one hM hfamM hfam hne hfin hdisj hno hCM hfM hf hc₀ hinj
  have hc₁₁ : c₁ ∈ zfRange g₁ :=
    hg₁Rng ▸ ZFSet.mem_sdiff.mpr ⟨hc₁, fun h ↦ h01 (ZFSet.mem_singleton.mp h).symm⟩
  have hRf₁M : Rf \ {c₀} ∈ M := hrud.sdiff_mem hRfM (hrud.singleton_mem (htr.mem_of_mem hRfM hc₀))
  obtain ⟨g₂, hg₂M, hg₂Fn, hg₂Rng, hg₂Inj⟩ :=
    fiberwise_inj_drop_one hM hfamM hfam hne hfin hdisj hno hRf₁M hg₁M hg₁Fn hc₁₁ hg₁Inj
  have hc₂₂ : c₂ ∈ zfRange g₂ := hg₂Rng ▸ ZFSet.mem_sdiff.mpr
    ⟨hg₁Rng ▸ ZFSet.mem_sdiff.mpr ⟨hc₂, fun h ↦ h02 (ZFSet.mem_singleton.mp h).symm⟩,
      fun h ↦ h12 (ZFSet.mem_singleton.mp h).symm⟩
  have hRf₂M : zfRange g₁ \ {c₁} ∈ M :=
    hrud.sdiff_mem (zfRange_mem hM hg₁M) (hrud.singleton_mem (htr.mem_of_mem hRfM hc₁))
  obtain ⟨g₃, hg₃M, hg₃Fn, _, hg₃Inj⟩ :=
    fiberwise_inj_drop_one hM hfamM hfam hne hfin hdisj hno hRf₂M hg₂M hg₂Fn hc₂₂ hg₂Inj
  have hRngEq : zfRange g₂ \ {c₂} = Rf \ {c₀, c₁, c₂} := by
    ext z
    simp only [hg₂Rng, hg₁Rng, ZFSet.mem_sdiff, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    tauto
  have hdedRf : IsZFDedekindFinite M Rf :=
    fiberwise_inj_image_dedekindFinite hM hfamM hfam hfin hno hfM hf hinj
  have hleRC : CardLE M Rf C := cardLE_of_subset hM hRfM hCM (zfRange_subset_of_isFunc hf)
  have hc₀M : c₀ ∈ M := htr.mem_of_mem hRfM hc₀
  have hc₁M : c₁ ∈ M := htr.mem_of_mem hRfM hc₁
  have hc₂M : c₂ ∈ M := htr.mem_of_mem hRfM hc₂
  have hlt2 : CardLT M (Rf \ {c₂}) C := cardLT_of_cardLT_of_cardLE hM
    (hrud.sdiff_mem hRfM (hrud.singleton_mem hc₂M)) hRfM hCM
    (cardLT_sdiff_singleton_of_isZFDedekindFinite hM hRfM hdedRf hc₂) hleRC
  have hlt12 : CardLT M (Rf \ {c₁, c₂}) C := cardLT_of_cardLT_of_cardLE hM
    (hrud.sdiff_mem hRfM (hrud.upair_mem hc₁M hc₂M)) hRfM hCM
    (cardLT_sdiff_of_isZFDedekindFinite hM hRfM (hrud.upair_mem hc₁M hc₂M) hdedRf
      ⟨c₁, ZFSet.mem_inter.mpr ⟨ZFSet.mem_insert _ _, hc₁⟩⟩) hleRC
  have hlt012 : CardLT M (Rf \ {c₀, c₁, c₂}) C := cardLT_of_cardLT_of_cardLE hM
    (hrud.sdiff_mem hRfM (hrud.insert_mem hc₀M (hrud.upair_mem hc₁M hc₂M))) hRfM hCM
    (cardLT_sdiff_of_isZFDedekindFinite hM hRfM
      (hrud.insert_mem hc₀M (hrud.upair_mem hc₁M hc₂M)) hdedRf
      ⟨c₀, ZFSet.mem_inter.mpr ⟨ZFSet.mem_insert _ _, hc₀⟩⟩) hleRC
  exact ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, h12, g₃, hg₃M, hRngEq ▸ hg₃Fn, hg₃Inj,
    hlt2, hlt12, hlt012⟩

/-! ### 2. Disjoint Sequences, $G_1(\mathcal{A}, T)$, $H_1$, and Cross-Edge Families -/

/-- Given any `S ∈ M`, `M` contains a countably infinite sequence `T_fn : ω → T` whose range `T`
is disjoint from `S`. -/
theorem exists_disjoint_seq_avoid (hM : M.IsZFModel) {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ T ∈ M, ∃ T_fn ∈ M, ZFSet.IsZFBijection ZFSet.omega T T_fn ∧ T ∩ S = ∅ := by
  let hrud := hM.isRudimentaryClosed
  let T := ({S} : ZFSet.{u}).prod ZFSet.omega.{u}
  have hTM : T ∈ M := hrud.prod_mem (hrud.singleton_mem hSM) hrud.omega_mem
  have hdisj : T ∩ S = ∅ := ZFSet.ext fun z ↦
    ⟨fun hz ↦ by
      obtain ⟨hzT, hzS⟩ := ZFSet.mem_inter.mp hz
      obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp hzT
      exact (pair_notMem_left S b ((ZFSet.mem_singleton.mp ha) ▸ hzS)).elim,
     fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  obtain ⟨T_fn, hTFnM, hTFn, hTFn_iff⟩ := exists_func_of_isDefTerm hM hrud.omega_mem hTM
    ((isDefTerm_const hSM).pair hM (isDefTerm_var 0))
    fun x hx ↦ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hx⟩
  refine ⟨T, hTM, T_fn, hTFnM, ⟨hTFn, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦ ?_, fun b hb ↦ ?_⟩, hdisj⟩
  · have hb₁ := (hTFn_iff ⟨a₁, hrud.mem_of_mem_omega ha₁⟩ ha₁ b).mp h₁
    have hb₂ := (hTFn_iff ⟨a₂, hrud.mem_of_mem_omega ha₂⟩ ha₂ b).mp h₂
    exact (ZFSet.pair_injective (hb₁.symm.trans hb₂)).2
  · obtain ⟨a, ha, n, hn, rfl⟩ := ZFSet.mem_prod.mp hb
    rw [ZFSet.mem_singleton.mp ha]
    exact ⟨n, hn, (hTFn_iff ⟨n, hrud.mem_of_mem_omega hn⟩ hn _).mpr rfl⟩

/-- Vertex set `(\bigcup_{n ∈ ω} A_n) ∪ T` of $G_1(\mathcal{A}, T)$ and $H_1$. -/
def g1Verts (fam T : ZFSet.{u}) : ZFSet.{u} := (zfRange fam).sUnion ∪ T

theorem g1Verts_def (fam T : ZFSet.{u}) :
    g1Verts fam T = (zfRange fam).sUnion ∪ T := by rfl

@[simp, grind =] theorem mem_g1Verts_iff {fam T v : ZFSet.{u}} :
    v ∈ g1Verts fam T ↔ v ∈ (zfRange fam).sUnion ∨ v ∈ T := by
  rw [g1Verts_def, ZFSet.mem_union]

theorem g1Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M) :
    g1Verts fam T ∈ M :=
  hM.isRudimentaryClosed.union_mem (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM)) hTM

/-- Edge set of $H_1(\mathcal{A}, T)$, consisting of spine edges `\{t_n, t_{n+1}\}` and cross
edges `\{t_n, x\}` for `n ∈ ω`, `x ∈ A_n`. -/
def h1Edges (fam T_fn : ZFSet.{u}) : ZFSet.{u} :=
  ((zfRange fam).sUnion ∪ zfRange T_fn).powerset.sep fun e ↦
    (∃ n ∈ ZFSet.omega, ∃ t₀ t₁, ZFSet.pair n t₀ ∈ T_fn ∧
      ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u})) ∨
    (∃ n ∈ ZFSet.omega, ∃ t₀ A, ZFSet.pair n t₀ ∈ T_fn ∧
      ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, e = ({t₀, x} : ZFSet.{u}))

theorem h1Edges_def (fam T_fn : ZFSet.{u}) : h1Edges fam T_fn =
    ((zfRange fam).sUnion ∪ zfRange T_fn).powerset.sep fun e ↦
      (∃ n ∈ ZFSet.omega, ∃ t₀ t₁, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u})) ∨
      (∃ n ∈ ZFSet.omega, ∃ t₀ A, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, e = ({t₀, x} : ZFSet.{u})) := by rfl

@[simp, grind =] theorem mem_h1Edges_iff {fam T_fn e : ZFSet.{u}} :
    e ∈ h1Edges fam T_fn ↔
      (∃ n ∈ ZFSet.omega, ∃ t₀ t₁, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u})) ∨
      (∃ n ∈ ZFSet.omega, ∃ t₀ A, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, e = ({t₀, x} : ZFSet.{u})) := by
  rw [h1Edges_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨ZFSet.mem_powerset.mpr fun z hz ↦ ?_, h⟩⟩
  rcases h with ⟨_, _, t₀, t₁, ht₀, ht₁, rfl⟩ | ⟨_, _, t₀, A, ht₀, hA, x, hx, rfl⟩
  · rcases mem_upair_iff.mp hz with rfl | rfl
    · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₀⟩))
    · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₁⟩))
  · rcases mem_upair_iff.mp hz with rfl | rfl
    · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₀⟩))
    · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hA⟩, hx⟩))

theorem h1Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T_fn ∈ M) :
    h1Edges fam T_fn ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let RT := zfRange T_fn; have hRTM : RT ∈ M := zfRange_mem hM hTM
  let V₀ := Rng.sUnion ∪ RT; have hV₀M : V₀ ∈ M := hrud.union_mem (hrud.sUnion_mem hRM) hRTM
  let P := V₀.powerset.sep (· ∈ M); have hPM : P ∈ M := hM.satisfiesPowerset V₀ hV₀M
  have hEq : h1Edges fam T_fn = P.sep fun e ↦
      (∃ n ∈ ZFSet.omega, ∃ t₀ ∈ RT, ∃ t₁ ∈ RT, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u})) ∨
      (∃ n ∈ ZFSet.omega, ∃ t₀ ∈ RT, ∃ A ∈ Rng, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, e = ({t₀, x} : ZFSet.{u})) := by
    ext e; rw [mem_h1Edges_iff, ZFSet.mem_sep]; refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦ ?_, ?_⟩
      · rcases h with ⟨_, _, t₀, t₁, ht₀, ht₁, rfl⟩ | ⟨_, _, t₀, A, ht₀, hA, x, hx, rfl⟩
        · rcases mem_upair_iff.mp hz with rfl | rfl
          · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₀⟩))
          · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₁⟩))
        · rcases mem_upair_iff.mp hz with rfl | rfl
          · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ht₀⟩))
          · exact ZFSet.mem_union.mpr
              (.inl (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hA⟩, hx⟩))
      · rcases h with ⟨_, _, t₀, t₁, ht₀, ht₁, rfl⟩ | ⟨_, _, t₀, A, ht₀, hA, x, hx, rfl⟩
        · exact hrud.upair_mem (htr.mem_of_mem hRTM (mem_zfRange.mpr ⟨_, ht₀⟩))
            (htr.mem_of_mem hRTM (mem_zfRange.mpr ⟨_, ht₁⟩))
        · exact hrud.upair_mem (htr.mem_of_mem hRTM (mem_zfRange.mpr ⟨_, ht₀⟩))
            (htr.mem_of_mem (hrud.sUnion_mem hRM)
              (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hA⟩, hx⟩))
    · rcases h with ⟨n, hn, t₀, t₁, ht₀, ht₁, rfl⟩ | ⟨n, hn, t₀, A, ht₀, hA, x, hx, rfl⟩
      · exact .inl ⟨n, hn, t₀, mem_zfRange.mpr ⟨_, ht₀⟩, t₁, mem_zfRange.mpr ⟨_, ht₁⟩,
          ht₀, ht₁, rfl⟩
      · exact .inr ⟨n, hn, t₀, mem_zfRange.mpr ⟨_, ht₀⟩, A, mem_zfRange.mpr ⟨_, hA⟩,
          ht₀, hA, x, hx, rfl⟩
    · rcases h with ⟨n, hn, t₀, _, t₁, _, h⟩ | ⟨n, hn, t₀, _, A, _, h⟩
      exacts [.inl ⟨n, hn, t₀, t₁, h⟩, .inr ⟨n, hn, t₀, A, h⟩]
  rw [hEq]
  refine sep_mem_of_isDef hM hPM <|
    ((isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hRTM).bex htr <|
      (isDefTerm_const hRTM).bex htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hTM)).and <|
        ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem
          (isDefTerm_const hTM)).and
        ((isDefTerm_var 3).eq ((isDefTerm_var 1).upair hM (isDefTerm_var 0)))).or <|
    ((isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hRTM).bex htr <|
      (isDefTerm_const hRM).bex htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hTM)).and <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
        (isDefTerm_var 0).bex htr <|
          (isDefTerm_var 4).eq ((isDefTerm_var 2).upair hM (isDefTerm_var 0)))

/-- Edge set of $G_1(\mathcal{A}, T)$: spine, cross, and intra-block edges `\{x, y\}`. -/
def g1Edges (fam T_fn : ZFSet.{u}) : ZFSet.{u} :=
  h1Edges fam T_fn ∪ ((zfRange fam).sUnion.powerset.sep fun e ↦
    ∃ n ∈ ZFSet.omega, ∃ A, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = ({x, y} : ZFSet.{u}))

theorem g1Edges_def (fam T_fn : ZFSet.{u}) : g1Edges fam T_fn =
    h1Edges fam T_fn ∪ ((zfRange fam).sUnion.powerset.sep fun e ↦
      ∃ n ∈ ZFSet.omega, ∃ A, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = ({x, y} : ZFSet.{u})) := by rfl

@[simp, grind =] theorem mem_g1Edges_iff {fam T_fn e : ZFSet.{u}} :
    e ∈ g1Edges fam T_fn ↔
      (∃ n ∈ ZFSet.omega, ∃ t₀ t₁, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u})) ∨
      (∃ n ∈ ZFSet.omega, ∃ t₀ A, ZFSet.pair n t₀ ∈ T_fn ∧
        ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, e = ({t₀, x} : ZFSet.{u})) ∨
      (∃ n ∈ ZFSet.omega, ∃ A, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = ({x, y} : ZFSet.{u})) := by
  rw [g1Edges_def, ZFSet.mem_union, mem_h1Edges_iff, ZFSet.mem_sep, or_assoc]
  refine or_congr_right (or_congr_right ⟨fun h ↦ h.2, fun ⟨n, hn, A, hA, x, hx, y, hy, hxy, heq⟩ ↦
    ⟨ZFSet.mem_powerset.mpr fun z hz ↦ by
      rcases mem_upair_iff.mp (heq ▸ hz) with rfl | rfl
      · exact ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hA⟩, hx⟩
      · exact ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hA⟩, hy⟩,
      n, hn, A, hA, x, hx, y, hy, hxy, heq⟩⟩)

theorem h1Edges_subset_g1Edges : h1Edges fam T_fn ⊆ g1Edges fam T_fn :=
  fun _ he ↦ ZFSet.mem_union.mpr (.inl he)

theorem g1Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T_fn ∈ M) :
    g1Edges fam T_fn ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let U₀ := Rng.sUnion; have hU₀M : U₀ ∈ M := hrud.sUnion_mem hRM
  let P := U₀.powerset.sep (· ∈ M); have hPM : P ∈ M := hM.satisfiesPowerset U₀ hU₀M
  have hC_eq : (U₀.powerset.sep fun e ↦ ∃ n ∈ ZFSet.omega, ∃ A, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = ({x, y} : ZFSet.{u})) = P.sep fun e ↦
      ∃ n ∈ ZFSet.omega, ∃ A ∈ Rng, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = ({x, y} : ZFSet.{u}) := by
    ext e; simp only [ZFSet.mem_sep, P, ZFSet.mem_powerset]
    refine ⟨fun ⟨hpow, n, hn, A, hA, x, hx, y, hy, hxy, heq⟩ ↦
      ⟨⟨hpow, heq ▸ hrud.upair_mem (htr.mem_of_mem hU₀M (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr
          ⟨n, hA⟩, hx⟩)) (htr.mem_of_mem hU₀M (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hA⟩,
          hy⟩))⟩, n, hn, A, mem_zfRange.mpr ⟨n, hA⟩, hA, x, hx, y, hy, hxy, heq⟩,
      fun ⟨⟨hpow, _⟩, n, hn, A, _, hA, x, hx, y, hy, hxy, heq⟩ ↦
        ⟨hpow, n, hn, A, hA, x, hx, y, hy, hxy, heq⟩⟩
  rw [g1Edges_def, hC_eq]
  refine hrud.union_mem (h1Edges_mem hM hfamM hTM) <| sep_mem_of_isDef hM hPM <|
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hRM).bex htr <|
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
      (isDefTerm_var 0).bex htr <| (isDefTerm_var 1).bex htr <|
        ((isDefTerm_var 1).eq (isDefTerm_var 0)).not.and <|
          (isDefTerm_var 4).eq ((isDefTerm_var 1).upair hM (isDefTerm_var 0))

/-- Cross-edge block `\{\{t, x\} \mid x \in A\}` incident to `t` and `A`. -/
noncomputable def crossEdgesBlock (t A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun x : ↥A ↦ {({t, x.1} : ZFSet.{u})}

theorem crossEdgesBlock_def (t A : ZFSet.{u}) :
    crossEdgesBlock t A = ZFSet.iUnion fun x : ↥A ↦ {({t, x.1} : ZFSet.{u})} := by rfl

@[simp, grind =] theorem mem_crossEdgesBlock_iff {t A e : ZFSet.{u}} :
    e ∈ crossEdgesBlock t A ↔ ∃ x ∈ A, e = ({t, x} : ZFSet.{u}) := by
  rw [crossEdgesBlock_def, ZFSet.mem_iUnion]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, ZFSet.mem_singleton.mp hx⟩,
    fun ⟨x, hx, heq⟩ ↦ ⟨⟨x, hx⟩, ZFSet.mem_singleton.mpr heq⟩⟩

theorem crossEdgesBlock_mem (hM : M.IsZFModel) {t A : ZFSet.{u}} (htM : t ∈ M) (hAM : A ∈ M) :
    crossEdgesBlock t A ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let P := (({t} : ZFSet.{u}) ∪ A).powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.union_mem (hrud.singleton_mem htM) hAM)
  have hEq : crossEdgesBlock t A = P.sep fun e ↦ ∃ x ∈ A, e = ({t, x} : ZFSet.{u}) := by
    ext e; rw [mem_crossEdgesBlock_iff, ZFSet.mem_sep]
    refine ⟨fun ⟨x, hx, he⟩ ↦ ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦ by
        rcases mem_upair_iff.mp (he ▸ hz) with rfl | rfl
        · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_singleton.mpr rfl))
        · exact ZFSet.mem_union.mpr (.inr hx),
        he ▸ hrud.upair_mem htM (htr.mem_of_mem hAM hx)⟩, x, hx, he⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hEq]
  exact sep_mem_of_isDef hM hPM <| (isDefTerm_const hAM).bex htr <|
    (isDefTerm_var 1).eq ((isDefTerm_const htM).upair hM (isDefTerm_var 0))

/-- $\omega$-indexed family assigning `crossEdgesBlock t_n A_n` to each `n ∈ ω`. -/
def crossEdgesFam (fam T_fn : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.omega.prod (h1Edges fam T_fn).powerset).sep fun p ↦
    ∃ n ∈ ZFSet.omega, ∃ t A, ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧
      p = ZFSet.pair n (crossEdgesBlock t A)

theorem crossEdgesFam_def (fam T_fn : ZFSet.{u}) : crossEdgesFam fam T_fn =
    (ZFSet.omega.prod (h1Edges fam T_fn).powerset).sep fun p ↦
      ∃ n ∈ ZFSet.omega, ∃ t A, ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧
        p = ZFSet.pair n (crossEdgesBlock t A) := by rfl

@[simp, grind =] theorem mem_crossEdgesFam_iff {fam T_fn p : ZFSet.{u}} :
    p ∈ crossEdgesFam fam T_fn ↔ ∃ n ∈ ZFSet.omega, ∃ t A,
      ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧
        p = ZFSet.pair n (crossEdgesBlock t A) := by
  rw [crossEdgesFam_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨n, hn, t, A, hnt, hnA, heq⟩ ↦ ⟨heq ▸ ZFSet.pair_mem_prod.mpr ⟨hn,
    ZFSet.mem_powerset.mpr fun e he ↦ let ⟨x, hx, heqx⟩ := mem_crossEdgesBlock_iff.mp he
      mem_h1Edges_iff.mpr (.inr ⟨n, hn, t, A, hnt, hnA, x, hx, heqx⟩)⟩,
    n, hn, t, A, hnt, hnA, heq⟩⟩

theorem pair_mem_crossEdgesFam_iff {fam T_fn n B : ZFSet.{u}} :
    ZFSet.pair n B ∈ crossEdgesFam fam T_fn ↔ n ∈ ZFSet.omega ∧
      ∃ t A, ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧ B = crossEdgesBlock t A := by
  rw [mem_crossEdgesFam_iff]
  refine ⟨fun ⟨m, hm, t, A, hmt, hmA, hp⟩ ↦ ?_,
    fun ⟨hn, t, A, hnt, hnA, hB⟩ ↦ ⟨n, hn, t, A, hnt, hnA, congrArg (ZFSet.pair n) hB⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact ⟨hm, t, A, hmt, hmA, rfl⟩

theorem crossEdgesFam_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T_fn ∈ M) :
    crossEdgesFam fam T_fn ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let H := h1Edges fam T_fn; have hHM : H ∈ M := h1Edges_mem hM hfamM hTM
  let PE := H.powerset.sep (· ∈ M); have hPEM : PE ∈ M := hM.satisfiesPowerset H hHM
  let RT := zfRange T_fn; have hRTM : RT ∈ M := zfRange_mem hM hTM
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  have hEq : crossEdgesFam fam T_fn = (ZFSet.omega.prod PE).sep fun p ↦
      ∃ n ∈ ZFSet.omega, ∃ t ∈ RT, ∃ A ∈ Rng, ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧
        ∃ B ∈ PE, p = ZFSet.pair n B ∧ (∀ e ∈ B, ∃ x ∈ A, e = ({t, x} : ZFSet.{u})) ∧
          (∀ x ∈ A, ({t, x} : ZFSet.{u}) ∈ B) := by
    ext p; rw [mem_crossEdgesFam_iff, ZFSet.mem_sep]
    refine ⟨fun ⟨n, hn, t, A, hnt, hnA, heq⟩ ↦ ?_,
      fun ⟨_, n, hn, t, _, A, _, hnt, hnA, B, _, hp, h1, h2⟩ ↦ ⟨n, hn, t, A, hnt, hnA,
        hp.trans (congrArg (ZFSet.pair n) (ZFSet.ext fun e ↦ ⟨fun he ↦
          mem_crossEdgesBlock_iff.mpr (h1 e he), fun he ↦ by
            obtain ⟨x, hx, heqx⟩ := mem_crossEdgesBlock_iff.mp he
            exact heqx ▸ h2 x hx⟩))⟩⟩
    have htM := htr.mem_of_mem hRTM (mem_zfRange.mpr ⟨_, hnt⟩)
    have hAM := htr.mem_of_mem hRM (mem_zfRange.mpr ⟨_, hnA⟩)
    have hBM : crossEdgesBlock t A ∈ M := crossEdgesBlock_mem hM htM hAM
    have hBsub : crossEdgesBlock t A ∈ PE := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun e he ↦
      let ⟨x, hx, heqx⟩ := mem_crossEdgesBlock_iff.mp he
      mem_h1Edges_iff.mpr (.inr ⟨n, hn, t, A, hnt, hnA, x, hx, heqx⟩), hBM⟩
    exact ⟨heq ▸ ZFSet.pair_mem_prod.mpr ⟨hn, hBsub⟩, n, hn, t, mem_zfRange.mpr ⟨_, hnt⟩, A,
      mem_zfRange.mpr ⟨_, hnA⟩, hnt, hnA, crossEdgesBlock t A, hBsub, heq,
      fun e he ↦ mem_crossEdgesBlock_iff.mp he,
      fun x hx ↦ mem_crossEdgesBlock_iff.mpr ⟨x, hx, rfl⟩⟩
  rw [hEq]
  refine sep_mem_of_isDef hM (hrud.prod_mem hrud.omega_mem hPEM) <|
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hRTM).bex htr <|
      (isDefTerm_const hRM).bex htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hTM)).and <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
        (isDefTerm_const hPEM).bex htr <|
          ((isDefTerm_var 4).eq ((isDefTerm_var 3).pair hM (isDefTerm_var 0))).and <|
          ((isDefTerm_var 0).ball htr <| (isDefTerm_var 2).bex htr <|
            (isDefTerm_var 1).eq ((isDefTerm_var 4).upair hM (isDefTerm_var 0))).and <|
          ((isDefTerm_var 1).ball htr <|
            ((isDefTerm_var 3).upair hM (isDefTerm_var 0)).mem (isDefTerm_var 1))

theorem crossEdgesFam_isFunc (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) :
    ZFSet.IsFunc ZFSet.omega (zfRange (crossEdgesFam fam T_fn)) (crossEdgesFam fam T_fn) := by
  refine ⟨fun p hp ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨n, hn, t, A, hnt, hnA, rfl⟩ := mem_crossEdgesFam_iff.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨hn, mem_zfRange.mpr ⟨n, pair_mem_crossEdgesFam_iff.mpr
      ⟨hn, t, A, hnt, hnA, rfl⟩⟩⟩
  · obtain ⟨t, hnt, hut⟩ := hT.2 n hn; obtain ⟨A, hnA, huA⟩ := hfam.2 n hn
    refine ⟨crossEdgesBlock t A, pair_mem_crossEdgesFam_iff.mpr ⟨hn, t, A, hnt, hnA, rfl⟩,
      fun B hB ↦ ?_⟩
    obtain ⟨_, t', A', hnt', hnA', rfl⟩ := pair_mem_crossEdgesFam_iff.mp hB
    rw [hut t' hnt', huA A' hnA']

theorem crossEdgesFam_sUnion_subset_h1Edges :
    (zfRange (crossEdgesFam fam T_fn)).sUnion ⊆ h1Edges fam T_fn := fun e he ↦ by
  obtain ⟨B, hBR, heB⟩ := ZFSet.mem_sUnion.mp he
  obtain ⟨n, hnB⟩ := mem_zfRange.mp hBR
  obtain ⟨hn, t, A, hnt, hnA, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hnB
  obtain ⟨x, hx, rfl⟩ := mem_crossEdgesBlock_iff.mp heB
  exact mem_h1Edges_iff.mpr (.inr ⟨n, hn, t, A, hnt, hnA, x, hx, rfl⟩)

theorem crossEdgesFam_nonempty (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) :
    ∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ crossEdgesFam fam T_fn → B ≠ ∅ := by
  intro i hi B hiB h0
  obtain ⟨_, t, A, _, hiA, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiB
  obtain ⟨x, hx⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne i hi A hiA)
  exact ZFSet.notMem_empty ({t, x} : ZFSet.{u})
    (h0 ▸ mem_crossEdgesBlock_iff.mpr ⟨x, hx, rfl⟩)

theorem crossEdgesFam_finite (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) :
    ∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ crossEdgesFam fam T_fn → Finite ↥B := by
  intro i hi B hiB
  obtain ⟨_, t, A, _, hiA, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiB
  have _ : Finite ↥A := hfin i hi A hiA
  refine Finite.of_surjective (fun x : ↥A ↦ (⟨({t, x.1} : ZFSet.{u}),
    mem_crossEdgesBlock_iff.mpr ⟨x.1, x.2, rfl⟩⟩ : ↥(crossEdgesBlock t A))) fun ⟨e, he⟩ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_crossEdgesBlock_iff.mp he; exact ⟨⟨x, hx⟩, rfl⟩

theorem crossEdgesFam_disjoint (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ B₁ B₂,
      ZFSet.pair i B₁ ∈ crossEdgesFam fam T_fn →
      ZFSet.pair j B₂ ∈ crossEdgesFam fam T_fn → B₁ ∩ B₂ = ∅ := by
  intro i hi j hj hij B₁ B₂ hiB₁ hjB₂
  obtain ⟨_, t₁, A₁, hit₁, hiA₁, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiB₁
  obtain ⟨_, t₂, A₂, hjt₂, hjA₂, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hjB₂
  refine ZFSet.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ (ZFSet.notMem_empty e he).elim⟩
  obtain ⟨he₁, he₂⟩ := ZFSet.mem_inter.mp he
  obtain ⟨x₁, hx₁, rfl⟩ := mem_crossEdgesBlock_iff.mp he₁
  obtain ⟨x₂, hx₂, heq⟩ := mem_crossEdgesBlock_iff.mp he₂
  have ht₁T : t₁ ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 hit₁)).2
  have hx₂U : x₂ ∈ (zfRange fam).sUnion :=
    ZFSet.mem_sUnion.mpr ⟨A₂, mem_zfRange.mpr ⟨j, hjA₂⟩, hx₂⟩
  rcases upair_eq_iff.mp heq with ⟨hteq, _⟩ | ⟨htx, _⟩
  · exact (hij (hT.2 i hi j hj t₁ hit₁ (hteq ▸ hjt₂))).elim
  · exact (ZFSet.notMem_empty t₁ (hdisjT ▸ ZFSet.mem_inter.mpr ⟨ht₁T, htx ▸ hx₂U⟩)).elim

theorem crossEdgesFam_not_hasPartialChoiceFunc (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hTM : T ∈ M) (hTFnM : T_fn ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam)) :
    ¬ HasPartialChoiceFunc M (zfRange (crossEdgesFam fam T_fn)) := by
  intro hp
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Bfam := crossEdgesFam fam T_fn
  have hBfamM : Bfam ∈ M := crossEdgesFam_mem hM hfamM hTFnM
  obtain ⟨J, hJM, hJω, hJInf, g, hgM, hg, hgmem⟩ :=
    indexed_partial_choice_of_hasPartialChoiceFunc_local hM hBfamM
      (crossEdgesFam_isFunc hfam hT) hp
  let Rng := zfRange fam; have hRM : Rng ∈ M := zfRange_mem hM hfamM
  let X := Rng.sUnion; have hXM : X ∈ M := hrud.sUnion_mem hRM
  let Rg : ZFSet.{u} → ZFSet.{u} → Prop := fun n x ↦
    ∃ t ∈ T, ∃ A ∈ Rng, ZFSet.pair n t ∈ T_fn ∧ ZFSet.pair n A ∈ fam ∧
      x ∈ A ∧ ZFSet.pair n ({t, x} : ZFSet.{u}) ∈ g
  let g' := (J.prod X).sep (fun p ↦ ∃ n ∈ J, ∃ x ∈ X, p = ZFSet.pair n x ∧ Rg n x)
  have hg'M : g' ∈ M := sep_graph_mem hM hJM hXM (R := Rg) <|
    (isDefTerm_const hTM).bex htr <| (isDefTerm_const hRM).bex htr <|
      (((isDefTerm_var 3).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hTFnM)).and <|
      (((isDefTerm_var 3).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfamM)).and <|
      ((isDefTerm_var 2).mem (isDefTerm_var 0)).and <|
        ((isDefTerm_var 3).pair hM ((isDefTerm_var 1).upair hM (isDefTerm_var 2))).mem
          (isDefTerm_const hgM)
  refine hno (hasPartialChoiceFunc_of_indexed hM hfamM hJM hJω hJInf hg'M hfam hne hdisj
      ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun n hn ↦ ?_⟩ fun n hn A x hnA hnx ↦ ?_)
  · obtain ⟨t, hnt, _⟩ := hT.2 n (hJω hn); obtain ⟨A, hnA, _⟩ := hfam.2 n (hJω hn)
    have hAR : A ∈ Rng := mem_zfRange.mpr ⟨n, hnA⟩
    have htT : t ∈ T := (ZFSet.pair_mem_prod.mp (hT.1 hnt)).2
    obtain ⟨e, hne_g, _⟩ := hg.2 n hn
    have heB := hgmem n hn (crossEdgesBlock t A) e
      (pair_mem_crossEdgesFam_iff.mpr ⟨hJω hn, t, A, hnt, hnA, rfl⟩) hne_g
    obtain ⟨x, hxA, rfl⟩ := mem_crossEdgesBlock_iff.mp heB
    have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩
    refine ⟨x, (mem_sep_pair_iff (R := Rg) hn hxX).mpr ⟨t, htT, A, hAR, hnt, hnA, hxA, hne_g⟩,
      fun x' hx' ↦ ?_⟩
    obtain ⟨t', ht'T, A', _, hnt', hnA', hx'A', hne'⟩ := (mem_sep_pair_iff (R := Rg) hn
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hx').1).2).mp hx'
    have htEq : t' = t := (hT.2 n (hJω hn)).unique hnt' hnt
    rw [htEq] at hne'
    have heq := (hg.2 n hn).unique hne' hne_g
    rcases upair_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨htx, _⟩
    · rfl
    · exact (ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr ⟨htT, htx ▸ hxX⟩)).elim
  · obtain ⟨_, _, A', _, _, hnA', hxA', _⟩ := (mem_sep_pair_iff (R := Rg) hn
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hnx).1).2).mp hnx
    exact ((hfam.2 n (hJω hn)).unique hnA' hnA) ▸ hxA'


attribute [nolint defsWithUnderscore]
  restrictFunc g1Verts h1Edges g1Edges crossEdgesBlock crossEdgesFam

end Papers.arxiv_2309_06116
