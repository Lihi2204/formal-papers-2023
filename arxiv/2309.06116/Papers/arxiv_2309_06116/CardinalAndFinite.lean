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

public import Papers.arxiv_2309_06116.Defs
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Section 2: Cardinal Arithmetic, Finiteness, Dedekind-Finiteness, and Disjoint Families

Choice-free $\mathsf{ZF}$ cardinal and finiteness infrastructure from Section 2 (along with the
disjoint-family and Hartogs surjection-free family constructions used in Sections 5 and 6) of
Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper
colorings, and covering properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved in
an arbitrary transitive $\mathsf{ZF}$ model under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {A B C I S U X Y Z c f fam g κ μ m x y : ZFSet.{u}} {n : ℕ}

/-! ### 0. Internal Definable-Term Combinators for `M` -/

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

private lemma IsDefTerm.atVars2 {k : ℕ} {t : (Fin 2 → M) → ZFSet.{u}}
    (ht : IsDefTerm M 2 t) (i j : Fin k) : IsDefTerm M k (fun xs ↦ t ![xs i, xs j]) :=
  ⟨fun xs ↦ ht.1 ![xs i, xs j], (ht.2.relabel ![0, i.succ, j.succ]).congr fun xs ↦ by
    rw [show (xs ∘ ![0, i.succ, j.succ]) ∘ Fin.succ = ![xs i.succ, xs j.succ] from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]; rfl⟩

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

/-! ### 1. Surjections, Relation Ranges, Rank Freshness, and Subset Injections in `M` -/

/-- `g` is a set-theoretic surjection from `X` onto `Y`. -/
def IsZFSurjection (X Y g : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc X Y g ∧ ∀ b ∈ Y, ∃ a ∈ X, ZFSet.pair a b ∈ g
theorem isZFSurjection_def (X Y g : ZFSet.{u}) :
    IsZFSurjection X Y g = (ZFSet.IsFunc X Y g ∧ ∀ b ∈ Y, ∃ a ∈ X, ZFSet.pair a b ∈ g) := by rfl
@[grind =] theorem isZFSurjection_iff :
    IsZFSurjection X Y g ↔ ZFSet.IsFunc X Y g ∧ ∀ b ∈ Y, ∃ a ∈ X, ZFSet.pair a b ∈ g := by rfl

/-- Range `{b | ∃ a, pair a b ∈ fam}` of a Kuratowski-pair relation `fam : ZFSet.{u}`. -/
def zfRange (fam : ZFSet.{u}) : ZFSet.{u} :=
  fam.sUnion.sUnion.sep (fun b ↦ ∃ a, ZFSet.pair a b ∈ fam)
theorem zfRange_def (fam : ZFSet.{u}) :
    zfRange fam = fam.sUnion.sUnion.sep (fun b ↦ ∃ a, ZFSet.pair a b ∈ fam) := by rfl

@[simp, grind =] theorem mem_zfRange : y ∈ zfRange fam ↔ ∃ a, ZFSet.pair a y ∈ fam := by
  rw [zfRange_def, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨a, h⟩ ↦ ⟨ZFSet.right_mem_sUnion_sUnion h, a, h⟩⟩

theorem zfRange_mem (hM : M.IsZFModel) (hfam : fam ∈ M) : zfRange fam ∈ M := by
  have hdom := hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem hfam)
  rw [zfRange_def]
  exact sep_mem_of_isDef hM hdom <| (ZFClass.IsDef.ex (((isDefTerm_var 0).pair hM
    (isDefTerm_var 1)).mem (isDefTerm_const hfam))).congr fun _ ↦ ⟨fun ⟨a, ha⟩ ↦
      ⟨⟨a, hM.isTransitiveClass.mem_of_mem hdom (ZFSet.left_mem_sUnion_sUnion ha)⟩, ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a.1, ha⟩⟩

theorem zfRange_subset_of_isFunc (hf : ZFSet.IsFunc I U fam) : zfRange fam ⊆ U :=
  fun _ hb ↦ let ⟨_, hab⟩ := mem_zfRange.mp hb; (ZFSet.pair_mem_prod.mp (hf.1 hab)).2

theorem isFunc_zfRange_of_isFunc (hf : ZFSet.IsFunc I U fam) :
    ZFSet.IsFunc I (zfRange fam) fam :=
  ⟨fun _ hp ↦ let ⟨a, ha, _, _, hpEq⟩ := ZFSet.mem_prod.mp (hf.1 hp)
    hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨ha, mem_zfRange.mpr ⟨a, hpEq ▸ hp⟩⟩, hf.2⟩

theorem pair_notMem_left (a b : ZFSet.{u}) : ZFSet.pair a b ∉ a := fun h ↦
  lt_asymm ((ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans
    (ZFSet.rank_lt_of_mem (ZFSet.mem_insert _ _))) (ZFSet.rank_lt_of_mem h)

theorem cardLE_of_subset (hM : M.IsZFModel) (hA : A ∈ M) (hX : X ∈ M) (hsub : A ⊆ X) :
    CardLE M A X := by
  obtain ⟨inc, hincM, hfn, hiff⟩ :=
    exists_func_of_isDefTerm hM hA hX (isDefTerm_var 0) fun x hx ↦ hsub hx
  exact cardLE_iff.mpr ⟨inc, hincM, hfn, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
    ((hiff ⟨a₁, hM.isTransitiveClass.mem_of_mem hA ha₁⟩ ha₁ b).mp h₁).symm.trans
      ((hiff ⟨a₂, hM.isTransitiveClass.mem_of_mem hA ha₂⟩ ha₂ b).mp h₂)⟩

/-! ### 2. Cantor–Schröder–Bernstein and Cardinal Order in `M` -/

theorem equipotent_iff_cardLE_and_cardLE (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) :
    Equipotent M X Y ↔ CardLE M X Y ∧ CardLE M Y X := by
  refine ⟨fun h ↦ ⟨h.cardLE, (h.symm hM hX hY).cardLE⟩, fun ⟨hXY, hYX⟩ ↦ ?_⟩
  obtain ⟨f, hfM, hf⟩ := cardLE_iff.mp hXY; obtain ⟨g, hgM, hg⟩ := cardLE_iff.mp hYX
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let P := X.powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset X hX
  let stepPred : ZFSet.{u} → ZFSet.{u} → Prop := fun S x ↦
    ∀ y ∈ Y, ZFSet.pair y x ∈ g → ∃ z ∈ S, ZFSet.pair z y ∈ f
  have hdefStep : ZFClass.IsDef M 2 (fun xs ↦ stepPred (xs 1).1 (xs 0).1) :=
    (isDefTerm_const hY).ball htr <| (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem
      (isDefTerm_const hgM)).imp <| (isDefTerm_var 2).bex htr <|
        ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hfM)
  let ℱ := P.sep (fun S ↦ ∀ x ∈ S, stepPred S x)
  have hℱM : ℱ ∈ M := sep_mem_of_isDef hM hPM ((isDefTerm_var 0).ball htr hdefStep)
  let A := ℱ.sUnion
  have hAM : A ∈ M := hrud.sUnion_mem hℱM
  have hAX : A ⊆ X := fun _ hx ↦ let ⟨_, hSℱ, hxS⟩ := ZFSet.mem_sUnion.mp hx
    ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp hSℱ).1).1 hxS
  have hApost : ∀ x ∈ A, stepPred A x := fun x hx y hy hyx ↦
    let ⟨S, hSℱ, hxS⟩ := ZFSet.mem_sUnion.mp hx
    let ⟨z, hzS, hzy⟩ := (ZFSet.mem_sep.mp hSℱ).2 x hxS y hy hyx
    ⟨z, ZFSet.mem_sUnion.mpr ⟨S, hSℱ, hzS⟩, hzy⟩
  let TA := X.sep (stepPred A)
  have hTAM : TA ∈ M := hM.sep_mem_param hX (P := fun ps x ↦ stepPred (ps 0).1 x)
    (hdefStep.congr fun _ ↦ Iff.rfl) ![⟨A, hAM⟩]
  have hTA_mem_ℱ : TA ∈ ℱ := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hTAM⟩, fun _ hx y hy hyx ↦
      let ⟨z, hzA, hzy⟩ := (ZFSet.mem_sep.mp hx).2 y hy hyx
      ⟨z, ZFSet.mem_sep.mpr ⟨hAX hzA, hApost z hzA⟩, hzy⟩⟩
  have hfix : ∀ x ∈ X, x ∈ A ↔ stepPred A x := fun x hxX ↦
    ⟨hApost x, fun hs ↦ ZFSet.mem_sUnion.mpr ⟨TA, hTA_mem_ℱ, ZFSet.mem_sep.mpr ⟨hxX, hs⟩⟩⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun x y ↦ (x ∈ A ∧ ZFSet.pair x y ∈ f) ∨ (x ∉ A ∧ ZFSet.pair y x ∈ g)
  let h := (X.prod Y).sep (fun p ↦ ∃ x ∈ X, ∃ y ∈ Y, p = ZFSet.pair x y ∧ R x y)
  have hhM : h ∈ M := sep_graph_mem hM hX hY (R := R) <|
    (((isDefTerm_var 1).mem (isDefTerm_const hAM)).and
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfM))).or
    (((isDefTerm_var 1).mem (isDefTerm_const hAM)).not.and
      (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hgM)))
  have hcod : ∀ {x y}, ZFSet.pair x y ∈ h → y ∈ Y :=
    fun hp ↦ (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hp).1).2
  refine equipotent_iff.mpr ⟨h, hhM, ⟨⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hxX ↦ ?_⟩,
    fun x₁ hx₁ x₂ hx₂ y h₁ h₂ ↦ ?_, fun y hyY ↦ ?_⟩⟩
  · by_cases hxA : x ∈ A
    · obtain ⟨y, hxy, huniq⟩ := hf.1.2 x hxX
      have hyY := (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).2
      refine ⟨y, (mem_sep_pair_iff hxX hyY).mpr (Or.inl ⟨hxA, hxy⟩), fun y' hy' ↦ ?_⟩
      rcases (mem_sep_pair_iff hxX (hcod hy')).mp hy' with ⟨_, hxy'⟩ | ⟨hnA, _⟩
      exacts [huniq y' hxy', (hnA hxA).elim]
    · have hnot : ¬ ∀ y ∈ Y, ZFSet.pair y x ∈ g → ∃ z ∈ A, ZFSet.pair z y ∈ f :=
        fun hs ↦ hxA ((hfix x hxX).mpr hs)
      push Not at hnot; obtain ⟨y, hyY, hyx, _⟩ := hnot
      refine ⟨y, (mem_sep_pair_iff hxX hyY).mpr (Or.inr ⟨hxA, hyx⟩), fun y' hy' ↦ ?_⟩
      rcases (mem_sep_pair_iff hxX (hcod hy')).mp hy' with ⟨hA', _⟩ | ⟨_, hy'x⟩
      exacts [(hxA hA').elim, hg.2 y' (hcod hy') y hyY x hy'x hyx]
  · rcases (mem_sep_pair_iff hx₁ (hcod h₁)).mp h₁ with ⟨hx₁A, hfx₁⟩ | ⟨hx₁nA, hgx₁⟩ <;>
    rcases (mem_sep_pair_iff hx₂ (hcod h₁)).mp h₂ with ⟨hx₂A, hfx₂⟩ | ⟨hx₂nA, hgx₂⟩
    · exact hf.2 x₁ hx₁ x₂ hx₂ y hfx₁ hfx₂
    · exact (hx₂nA ((hfix x₂ hx₂).mpr fun y' hy'Y hy'x₂ ↦
        ⟨x₁, hx₁A, hg.2 y' hy'Y y (hcod h₁) x₂ hy'x₂ hgx₂ ▸ hfx₁⟩)).elim
    · exact (hx₁nA ((hfix x₁ hx₁).mpr fun y' hy'Y hy'x₁ ↦
        ⟨x₂, hx₂A, hg.2 y' hy'Y y (hcod h₁) x₁ hy'x₁ hgx₁ ▸ hfx₂⟩)).elim
    · exact (hg.1.2 y (hcod h₁)).unique hgx₁ hgx₂
  · by_cases hex : ∃ x ∈ A, ZFSet.pair x y ∈ f
    · obtain ⟨x, hxA, hxy⟩ := hex
      exact ⟨x, hAX hxA, (mem_sep_pair_iff (hAX hxA) hyY).mpr (Or.inl ⟨hxA, hxy⟩)⟩
    · obtain ⟨x, hyx, _⟩ := hg.1.2 y hyY
      have hxX := (ZFSet.pair_mem_prod.mp (hg.1.1 hyx)).2
      exact ⟨x, hxX, (mem_sep_pair_iff hxX hyY).mpr
        (Or.inr ⟨fun hxA ↦ hex (((hfix x hxX).mp hxA) y hyY hyx), hyx⟩)⟩

theorem cardinalLE_refl (hM : M.IsZFModel) (hκ : IsZFCardinal M κ) : CardinalLE M κ κ :=
  let ⟨_, hX, hEq⟩ := isZFCardinal_iff.mp hκ
  hEq ▸ (cardinalLE_scottCard_iff hM hX hX).mpr (CardLE.refl hM hX)

theorem cardinalLE_trans (hM : M.IsZFModel) {ν : ZFSet.{u}}
    (h₁ : CardinalLE M κ μ) (h₂ : CardinalLE M μ ν) : CardinalLE M κ ν := by
  obtain ⟨X, hX, Y, hY, rfl, hμEq, hXY⟩ := cardinalLE_iff.mp h₁
  obtain ⟨Y', hY', Z, hZ, hμEq', rfl, hY'Z⟩ := cardinalLE_iff.mp h₂
  have hYY' := (scottCard_eq_iff_equipotent hM hY hY').mp (hμEq.symm.trans hμEq')
  exact (cardinalLE_scottCard_iff hM hX hZ).mpr
    ((hXY.trans hM hX hY hY' hYY'.cardLE).trans hM hX hY' hZ hY'Z)

theorem cardinalLE_antisymm (hM : M.IsZFModel) (hκ : IsZFCardinal M κ) (hμ : IsZFCardinal M μ)
    (h₁ : CardinalLE M κ μ) (h₂ : CardinalLE M μ κ) : κ = μ := by
  obtain ⟨X, hX, rfl⟩ := isZFCardinal_iff.mp hκ; obtain ⟨Y, hY, rfl⟩ := isZFCardinal_iff.mp hμ
  exact (scottCard_eq_iff_equipotent hM hX hY).mpr <|
    (equipotent_iff_cardLE_and_cardLE hM hX hY).mpr
      ⟨(cardinalLE_scottCard_iff hM hX hY).mp h₁, (cardinalLE_scottCard_iff hM hY hX).mp h₂⟩

theorem not_cardLE_of_cardLT (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (h : CardLT M X Y) :
    ¬ CardLE M Y X := fun hYX ↦
  (cardLT_iff.mp h).2 ((equipotent_iff_cardLE_and_cardLE hM hX hY).mpr ⟨(cardLT_iff.mp h).1, hYX⟩)

theorem cardLT_irrefl (hM : M.IsZFModel) (hX : X ∈ M) : ¬ CardLT M X X :=
  fun h ↦ (cardLT_iff.mp h).2 (Equipotent.refl hM hX)

theorem cardLT_of_cardLT_of_cardLE (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (hZ : Z ∈ M)
    (h₁ : CardLT M X Y) (h₂ : CardLE M Y Z) : CardLT M X Z := by
  rw [cardLT_iff] at h₁ ⊢
  exact ⟨h₁.1.trans hM hX hY hZ h₂, fun hXZ ↦ h₁.2 <|
    (equipotent_iff_cardLE_and_cardLE hM hX hY).mpr
      ⟨h₁.1, h₂.trans hM hY hZ hX (hXZ.symm hM hX hZ).cardLE⟩⟩

theorem cardLT_of_cardLE_of_cardLT (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (hZ : Z ∈ M)
    (h₁ : CardLE M X Y) (h₂ : CardLT M Y Z) : CardLT M X Z := by
  rw [cardLT_iff] at h₂ ⊢
  exact ⟨h₁.trans hM hX hY hZ h₂.1, fun hXZ ↦ h₂.2 <|
    (equipotent_iff_cardLE_and_cardLE hM hY hZ).mpr
      ⟨h₂.1, (hXZ.symm hM hX hZ).cardLE.trans hM hZ hX hY h₁⟩⟩

theorem CardLT.trans (hM : M.IsZFModel) (hX : X ∈ M) (hY : Y ∈ M) (hZ : Z ∈ M)
    (h₁ : CardLT M X Y) (h₂ : CardLT M Y Z) : CardLT M X Z :=
  cardLT_of_cardLT_of_cardLE hM hX hY hZ h₁ (cardLT_iff.mp h₂).1

/-! ### 3. Scott Cardinal Membership in `M` -/

theorem rank_toZFSet_mem_of_mem (hM : M.IsZFModel) (hX : X ∈ M) : X.rank.toZFSet ∈ M :=
  hM.rank_toZFSet_mem hX
theorem rankSlice_mem_of_toZFSet_mem (hM : M.IsZFModel) {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) :
    ZFClass.rankSlice M α ∈ M := hM.rankSlice_mem hα
theorem leastEquipotentRank_le_rank (hM : M.IsZFModel) (hX : X ∈ M) :
    leastEquipotentRank M X ≤ X.rank :=
  leastEquipotentRank_def M X ▸ csInf_le' ⟨X, hX, Equipotent.refl hM hX, rfl⟩
theorem leastEquipotentRank_toZFSet_mem (hM : M.IsZFModel) (hX : X ∈ M) :
    (leastEquipotentRank M X).toZFSet ∈ M :=
  hM.toZFSet_mem_of_le (hM.rank_toZFSet_mem hX) (leastEquipotentRank_le_rank hM hX)

private lemma isDef_isZFInjection (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ t₃ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) (ht₃ : IsDefTerm M k t₃) :
    ZFClass.IsDef M k (fun xs ↦ ZFSet.IsZFInjection (t₁ xs) (t₂ xs) (t₃ xs)) := by
  let htr := hM.isTransitiveClass
  have hdInj : ZFClass.IsDef M k (fun xs ↦ ∀ a₁ ∈ t₁ xs, ∀ a₂ ∈ t₁ xs, ∀ b ∈ t₂ xs,
      ZFSet.pair a₁ b ∈ t₃ xs → ZFSet.pair a₂ b ∈ t₃ xs → a₁ = a₂) :=
    ht₁.ball htr (P := fun xs a₁ ↦ ∀ a₂ ∈ t₁ xs, ∀ b ∈ t₂ xs,
        ZFSet.pair a₁ b ∈ t₃ xs → ZFSet.pair a₂ b ∈ t₃ xs → a₁ = a₂) <|
    ht₁.lift.ball htr (P := fun ys a₂ ↦ ∀ b ∈ t₂ (ys ∘ Fin.succ),
        ZFSet.pair (ys 0).1 b ∈ t₃ (ys ∘ Fin.succ) →
        ZFSet.pair a₂ b ∈ t₃ (ys ∘ Fin.succ) → (ys 0).1 = a₂) <|
    ht₂.lift.lift.ball htr (P := fun zs b ↦
        ZFSet.pair (zs 1).1 b ∈ t₃ ((zs ∘ Fin.succ) ∘ Fin.succ) →
        ZFSet.pair (zs 0).1 b ∈ t₃ ((zs ∘ Fin.succ) ∘ Fin.succ) → (zs 1).1 = (zs 0).1) <|
      ((((isDefTerm_var 2).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
       (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem ht₃.lift.lift.lift).imp <|
        (isDefTerm_var 2).eq (isDefTerm_var 1))
  refine ((ht₁.isFunc hM ht₂ ht₃).and hdInj).congr fun _ ↦ ?_
  rw [ZFSet.isZFInjection_iff]
  exact and_congr_right fun hfn ↦ ⟨fun h a₁ ha₁ a₂ ha₂ b _ ↦ h a₁ ha₁ a₂ ha₂ b,
    fun h a₁ ha₁ a₂ ha₂ b h₁ ↦ h a₁ ha₁ a₂ ha₂ b (ZFSet.pair_mem_prod.mp (hfn.1 h₁)).2 h₁⟩

theorem scottCard_mem (hM : M.IsZFModel) (hX : X ∈ M) : scottCard M X ∈ M := by
  have hsliceM : ZFClass.rankSlice M (leastEquipotentRank M X + 1) ∈ M :=
    hM.rankSlice_mem (hM.add_one_toZFSet_mem (leastEquipotentRank_toZFSet_mem hM hX))
  have hdEqv : ZFClass.IsDef M 1 (fun xs ↦ Equipotent M (xs 0).1 X) :=
    ((ZFClass.IsDef.ex (isDef_isZFInjection hM (isDefTerm_var 1) (isDefTerm_const hX)
        (isDefTerm_var 0))).and
      (ZFClass.IsDef.ex (isDef_isZFInjection hM (isDefTerm_const hX) (isDefTerm_var 1)
        (isDefTerm_var 0)))).congr fun xs ↦ by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [equipotent_iff_cardLE_and_cardLE hM (xs 0).2 hX, cardLE_iff, cardLE_iff]
      exact ⟨fun ⟨⟨f, hfM, hf⟩, ⟨g, hgM, hg⟩⟩ ↦ ⟨⟨⟨f, hfM⟩, hf⟩, ⟨⟨g, hgM⟩, hg⟩⟩,
        fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ ↦ ⟨⟨f.1, f.2, hf⟩, ⟨g.1, g.2, hg⟩⟩⟩
  rw [scottCard_def]; exact sep_mem_of_isDef hM hsliceM hdEqv

theorem IsZFCardinal.mem (hM : M.IsZFModel) (hm : IsZFCardinal M m) : m ∈ M := by
  obtain ⟨X, hX, rfl⟩ := isZFCardinal_iff.mp hm; exact scottCard_mem hM hX

/-! ### 4. Finiteness in `M` vs. Ambient `Finite` and Finite Unions -/

/-- Set `X` is finite inside `M` if it is equipotent in `M` to a finite von Neumann ordinal. -/
def IsZFFinite (M : ZFClass.{u}) (X : ZFSet.{u}) : Prop :=
  ∃ n : ℕ, Equipotent M (n : Ordinal.{u}).toZFSet X
theorem isZFFinite_def (M : ZFClass.{u}) (X : ZFSet.{u}) :
    IsZFFinite M X = ∃ n : ℕ, Equipotent M (n : Ordinal.{u}).toZFSet X := by rfl
@[grind =] theorem isZFFinite_iff :
    IsZFFinite M X ↔ ∃ n : ℕ, Equipotent M (n : Ordinal.{u}).toZFSet X := by rfl

private lemma natCast_lt_omega0_ord (n : ℕ) : (n : Ordinal.{u}) < Ordinal.omega0 :=
  Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private noncomputable def finEquivNatOrdinalToZFSet (n : ℕ) :
    Fin n ≃ ↥((n : Ordinal.{u}).toZFSet) :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨(i.1 : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr i.2)⟩)
    ⟨fun _ _ h ↦ Fin.ext (Nat.cast_injective (Ordinal.toZFSet_injective
        (congrArg Subtype.val h))),
      fun ⟨_, hz⟩ ↦ let ⟨_, hβ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hz
        let ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hβ.trans (natCast_lt_omega0_ord n))
        ⟨⟨k, Nat.cast_lt.mp (hk ▸ hβ)⟩, Subtype.ext (hk ▸ hEq)⟩⟩

private noncomputable def equivOfIsZFBijection {A B f : ZFSet.{u}}
    (hf : ZFSet.IsZFBijection A B f) : ↥A ≃ ↥B :=
  Equiv.ofBijective (zfFuncToMap hf.1)
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hf.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (zfFuncToMap hf.1 x₁).1
        (pair_zfFuncToMap_mem hf.1 x₁) (by rw [h]; exact pair_zfFuncToMap_mem hf.1 x₂)),
      fun y ↦ let ⟨a, ha, hay⟩ := hf.2.2 y.1 y.2
        ⟨⟨a, ha⟩, (zfFuncToMap_eq_iff hf.1 ⟨a, ha⟩ y).mpr hay⟩⟩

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

theorem IsZFFinite.finite (h : IsZFFinite M X) : Finite ↥X := by
  obtain ⟨n, heqv⟩ := isZFFinite_iff.mp h; obtain ⟨f, _, hf⟩ := equipotent_iff.mp heqv
  exact Finite.of_equiv (Fin n) ((finEquivNatOrdinalToZFSet n).trans (equivOfIsZFBijection hf))

theorem ncard_eq_of_equipotent_natCast (h : Equipotent M (n : Ordinal.{u}).toZFSet X) :
    Nat.card ↥X = n := by
  obtain ⟨f, _, hf⟩ := equipotent_iff.mp h
  exact (Nat.card_congr (((finEquivNatOrdinalToZFSet n).trans (equivOfIsZFBijection hf)).symm)
    ).trans (Nat.card_fin n)

theorem equipotent_natCast_ncard (hM : M.IsZFModel) (hX : X ∈ M) (hfin : Finite ↥X) :
    Equipotent M (Nat.card ↥X : Ordinal.{u}).toZFSet X := by
  have _ : Finite ↥X := hfin; let m := Nat.card ↥X
  let e : Fin m ≃ ↥X := (Finite.equivFin ↥X).symm; let eDom := finEquivNatOrdinalToZFSet m
  let hrud := hM.isRudimentaryClosed; let g := fun i ↦ ZFSet.pair (eDom i).1 (e i).1
  have hgM : ZFSet.range g ∈ M := hrud.range_fin_mem fun i ↦
    hrud.pair_mem (hrud.natCast_toZFSet_mem i.1) (hM.isTransitiveClass.mem_of_mem hX (e i).2)
  obtain ⟨hfn, hiff⟩ := isFunc_fin_range eDom e
  refine equipotent_iff.mpr ⟨ZFSet.range g, hgM, ⟨hfn, fun a₁ _ a₂ _ b h₁ h₂ ↦ ?_,
    fun b hb ↦ let ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
      ⟨(eDom i).1, (eDom i).2, (hiff i b).mpr (congrArg Subtype.val hi).symm⟩⟩⟩
  obtain ⟨i, hi⟩ := ZFSet.mem_range.mp h₁; obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h₂
  obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hi; obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hj
  exact ha₁.symm.trans ((congrArg (fun idx ↦ (eDom idx).1)
    (e.injective (Subtype.ext (hb₁.trans hb₂.symm)))).trans ha₂)

theorem isZFFinite_iff_finite (hM : M.IsZFModel) (hX : X ∈ M) :
    IsZFFinite M X ↔ Finite ↥X :=
  ⟨IsZFFinite.finite, fun hfin ↦ ⟨Nat.card ↥X, equipotent_natCast_ncard hM hX hfin⟩⟩

theorem equipotent_natCast_iff_ncard (hM : M.IsZFModel) (hX : X ∈ M) (hfin : Finite ↥X) :
    Equipotent M (n : Ordinal.{u}).toZFSet X ↔ Nat.card ↥X = n :=
  ⟨ncard_eq_of_equipotent_natCast, fun h ↦ h ▸ equipotent_natCast_ncard hM hX hfin⟩

theorem isZFInfinite_iff_not_isZFFinite (hM : M.IsZFModel) (hX : X ∈ M) :
    IsZFInfinite X ↔ ¬ IsZFFinite M X := by
  rw [isZFInfinite_iff, isZFFinite_iff_finite hM hX, not_finite_iff_infinite]

theorem finite_sUnion (hX : Finite ↥X) (hall : ∀ a ∈ X, Finite ↥a) :
    Finite ↥(ZFSet.sUnion X) :=
  have _ : Finite ↥X := hX; have _ : ∀ a : ↥X, Finite ↥a.1 := fun a ↦ hall a.1 a.2
  Finite.of_surjective (fun (p : Σ a : ↥X, ↥a.1) ↦
    (⟨p.2.1, ZFSet.mem_sUnion.mpr ⟨p.1.1, p.1.2, p.2.2⟩⟩ : ↥(ZFSet.sUnion X)))
    fun ⟨z, hz⟩ ↦ let ⟨a, haX, hza⟩ := ZFSet.mem_sUnion.mp hz; ⟨⟨⟨a, haX⟩, ⟨z, hza⟩⟩, rfl⟩

theorem isZFFinite_sUnion (hM : M.IsZFModel) (hX : X ∈ M) (hfin : IsZFFinite M X)
    (hall : ∀ a ∈ X, IsZFFinite M a) : IsZFFinite M (ZFSet.sUnion X) :=
  (isZFFinite_iff_finite hM (hM.isRudimentaryClosed.sUnion_mem hX)).mpr
    (finite_sUnion hfin.finite fun a ha ↦ (hall a ha).finite)

/-! ### 5. Dedekind-Finiteness Equivalence (`main.tex:181-187`, Definition 2.5) -/

private lemma mem_omega_iff_exists_nat {z : ZFSet.{u}} :
    z ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, z = (n : Ordinal.{u}).toZFSet := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  exact ⟨fun ⟨_, hβ, hEq⟩ ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβ; ⟨n, hn ▸ hEq.symm⟩,
    fun ⟨n, hEq⟩ ↦ ⟨n, natCast_lt_omega0_ord n, hEq.symm⟩⟩

private lemma insert_natCast_toZFSet (n : ℕ) : insert (n : Ordinal.{u}).toZFSet
    (n : Ordinal.{u}).toZFSet = ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

theorem isZFDedekindFinite_of_finite (hfin : Finite ↥X) : IsZFDedekindFinite M X := by
  rw [isZFDedekindFinite_iff, cardLE_iff]; rintro ⟨f, _, hf⟩
  have hω : ∀ k : ℕ, (k : Ordinal.{u}).toZFSet ∈ ZFSet.omega :=
    fun k ↦ mem_omega_iff_exists_nat.mpr ⟨k, rfl⟩
  have hinj : Function.Injective
      (fun k : ℕ ↦ zfFuncToMap hf.1 ⟨(k : Ordinal.{u}).toZFSet, hω k⟩) := fun m k hmk ↦
    Nat.cast_injective <| Ordinal.toZFSet_injective <| hf.2 _ (hω m) _ (hω k) _
      (pair_zfFuncToMap_mem hf.1 ⟨(m : Ordinal.{u}).toZFSet, hω m⟩)
      ((congrArg Subtype.val hmk).symm ▸
        pair_zfFuncToMap_mem hf.1 ⟨(k : Ordinal.{u}).toZFSet, hω k⟩)
  have _ : Finite ↥X := hfin; have _ : Finite ℕ := Finite.of_injective _ hinj; exact not_finite ℕ

theorem IsZFFinite.isZFDedekindFinite (h : IsZFFinite M X) : IsZFDedekindFinite M X :=
  isZFDedekindFinite_of_finite h.finite

theorem isZFDedekindFinite_iff_forall_ssubset_cardLT (hM : M.IsZFModel) (hX : X ∈ M) :
    IsZFDedekindFinite M X ↔ ∀ A ∈ M, A ⊂ X → CardLT M A X := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ⟨fun hded A hAM hAX ↦ ?_, fun hall ↦ ?_⟩
  · rw [cardLT_iff]; refine ⟨cardLE_of_subset hM hAM hX hAX.1, fun heqv ↦ ?_⟩
    obtain ⟨g, hgM, hg⟩ := equipotent_iff.mp (heqv.symm hM hAM hX)
    obtain ⟨x₀, hx₀X, hx₀nA⟩ : ∃ x₀ ∈ X, x₀ ∉ A := by by_contra! hsub; exact hAX.2 hsub
    have hx₀M : x₀ ∈ M := htr.mem_of_mem hX hx₀X
    let step : ↥X → ↥X := fun x ↦ ⟨(zfFuncToMap hg.1 x).1, hAX.1 (zfFuncToMap hg.1 x).2⟩
    have hstep_inj : Function.Injective step := fun x₁ x₂ h ↦ Subtype.ext
      (hg.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (step x₁).1 (pair_zfFuncToMap_mem hg.1 x₁)
        ((congrArg Subtype.val h : (step x₁).1 = (step x₂).1) ▸ pair_zfFuncToMap_mem hg.1 x₂))
    let orb : ℕ → ↥X := fun n ↦ step^[n] ⟨x₀, hx₀X⟩
    have horb_lt : ∀ {m k : ℕ}, m < k → orb m ≠ orb k := fun {m k} hlt hmk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hfix0 := hstep_inj.iterate m (by simpa [orb, Function.iterate_add_apply] using hmk)
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hfix0
      have hval : x₀ = (zfFuncToMap hg.1 (step^[d] ⟨x₀, hx₀X⟩)).1 := congrArg Subtype.val hfix0
      exact hx₀nA (hval ▸ (zfFuncToMap hg.1 (step^[d] ⟨x₀, hx₀X⟩)).2)
    have horb_inj : Function.Injective orb := fun m k hmk ↦ (lt_trichotomy m k).elim
      (fun h ↦ (horb_lt h hmk).elim) (fun h ↦ h.elim id fun hgt ↦ (horb_lt hgt hmk.symm).elim)
    let isIterSeq : ZFSet.{u} → ZFSet.{u} → Prop := fun u s ↦
      ZFSet.IsFunc (insert u u) X s ∧ ZFSet.pair ∅ x₀ ∈ s ∧
        ∀ k ∈ u, ∀ z ∈ X, ∀ w ∈ X, ZFSet.pair k z ∈ s → ZFSet.pair z w ∈ g →
          ZFSet.pair (insert k k) w ∈ s
    have hdefIter : ZFClass.IsDef M 2 (fun xs ↦ isIterSeq (xs 1).1 (xs 0).1) :=
      (((isDefTerm_var 1).succ hM).isFunc hM (isDefTerm_const hX) (isDefTerm_var 0)).and <|
      (((isDefTerm_const hrud.empty_mem).pair hM (isDefTerm_const hx₀M)).mem
        (isDefTerm_var 0)).and <|
      (isDefTerm_var 1).ball htr <| (isDefTerm_const hX).ball htr <|
      (isDefTerm_const hX).ball htr <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 3)).imp <|
        (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hgM)).imp <|
          (((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem (isDefTerm_var 3)
    have hsound : ∀ (n : ℕ) (s : ZFSet.{u}), isIterSeq (n : Ordinal.{u}).toZFSet s →
        ∀ m ≤ n, ZFSet.pair (m : Ordinal.{u}).toZFSet (orb m).1 ∈ s := fun n s ⟨_, h0, hs⟩ m ↦ by
      induction m with
      | zero => intro _; simpa [Ordinal.toZFSet_zero, orb] using h0
      | succ m ih =>
        intro hm1
        have hnext := hs _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Nat.cast_lt.mpr (Nat.lt_of_succ_le hm1))) (orb m).1 (orb m).2 (orb (m + 1)).1
          (orb (m + 1)).2 (ih (Nat.lt_of_succ_le hm1).le)
          (by simp [orb, step, Function.iterate_succ_apply'])
        rwa [insert_natCast_toZFSet m] at hnext
    have hexSeq : ∀ n : ℕ, ∃ s : M, isIterSeq (n : Ordinal.{u}).toZFSet s.1 := fun n ↦ by
      let eDom := finEquivNatOrdinalToZFSet (n + 1)
      let S := ZFSet.range fun i : Fin (n + 1) ↦ ZFSet.pair (eDom i).1 (orb i.1).1
      have hSM : S ∈ M := hrud.range_fin_mem fun i ↦
        hrud.pair_mem (hrud.natCast_toZFSet_mem i.1) (htr.mem_of_mem hX (orb i.1).2)
      obtain ⟨hfn, hiff⟩ := isFunc_fin_range eDom (fun i : Fin (n + 1) ↦ orb i.1)
      refine ⟨⟨S, hSM⟩, insert_natCast_toZFSet n ▸ hfn, ?_, fun k hk z _ w _ hkz hzw ↦ ?_⟩
      · rw [← Ordinal.toZFSet_zero, ← Nat.cast_zero (R := Ordinal.{u})]
        exact (hiff ⟨0, Nat.zero_lt_succ n⟩ _).mpr rfl
      · obtain ⟨i, hi⟩ := (finEquivNatOrdinalToZFSet n).surjective ⟨k, hk⟩
        have hkEq : (i.1 : Ordinal.{u}).toZFSet = k := congrArg Subtype.val hi
        have hkz' : ZFSet.pair (eDom ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 z ∈ S :=
          (hkEq ▸ hkz : ZFSet.pair (i.1 : Ordinal.{u}).toZFSet z ∈ S)
        have hwEq : w = (orb (i.1 + 1)).1 := (hg.1.2 (orb i.1).1 (orb i.1).2).unique
          ((hiff ⟨i.1, Nat.lt_succ_of_lt i.2⟩ z).mp hkz' ▸ hzw)
          (by simp [orb, step, Function.iterate_succ_apply'])
        rw [← hkEq, insert_natCast_toZFSet, hwEq]
        exact (hiff ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ _).mpr rfl
    let RF : ZFSet.{u} → ZFSet.{u} → Prop :=
      fun u y ↦ ∃ s : M, isIterSeq u s.1 ∧ ZFSet.pair u y ∈ s.1
    let F := (ZFSet.omega.prod X).sep (fun p ↦
      ∃ u ∈ ZFSet.omega, ∃ y ∈ X, p = ZFSet.pair u y ∧ RF u y)
    have hFM : F ∈ M := sep_graph_mem hM hrud.omega_mem hX (R := RF) <|
      ZFClass.IsDef.ex <| ((hdefIter.relabel ![0, 2]).congr fun _ ↦ Iff.rfl).and <|
        (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 0))
    have hF_iff : ∀ (n : ℕ) (y : ZFSet.{u}),
        ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ F ↔ y = (orb n).1 := fun n y ↦ by
      have hnω : (n : Ordinal.{u}).toZFSet ∈ ZFSet.omega := mem_omega_iff_exists_nat.mpr ⟨n, rfl⟩
      refine ⟨fun hp ↦ ?_, fun hyEq ↦ hyEq ▸ let ⟨s, hs⟩ := hexSeq n
        (mem_sep_pair_iff (R := RF) hnω (orb n).2).mpr ⟨s, hs, hsound n s.1 hs n le_rfl⟩⟩
      obtain ⟨s, hs, hps⟩ :=
        (mem_sep_pair_iff (R := RF) hnω (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hp).1).2).mp hp
      exact (hs.1.2 _ (ZFSet.mem_insert _ _)).unique hps (hsound n s.1 hs n le_rfl)
    refine isZFDedekindFinite_iff.mp hded (cardLE_iff.mpr ⟨F, hFM,
      ⟨⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ y h₁ h₂ ↦ ?_⟩⟩)
    · obtain ⟨n, rfl⟩ := mem_omega_iff_exists_nat.mp hu
      exact ⟨(orb n).1, (hF_iff n _).mpr rfl, fun y hy ↦ (hF_iff n y).mp hy⟩
    · obtain ⟨n₁, rfl⟩ := mem_omega_iff_exists_nat.mp hu₁
      obtain ⟨n₂, rfl⟩ := mem_omega_iff_exists_nat.mp hu₂
      exact congrArg (fun k : ℕ ↦ (k : Ordinal.{u}).toZFSet)
        (horb_inj (Subtype.ext (((hF_iff n₁ y).mp h₁).symm.trans ((hF_iff n₂ y).mp h₂))))
  · rw [isZFDedekindFinite_iff]; intro hle; obtain ⟨f, hfM, hf⟩ := cardLE_iff.mp hle
    have h0ω : (∅ : ZFSet.{u}) ∈ ZFSet.omega :=
      mem_omega_iff_exists_nat.mpr ⟨0, Ordinal.toZFSet_zero.symm⟩
    obtain ⟨x₀, hx₀f, _⟩ := hf.1.2 ∅ h0ω
    have hx₀X : x₀ ∈ X := (ZFSet.pair_mem_prod.mp (hf.1.1 hx₀f)).2
    let A := X \ {x₀}
    have hAM : A ∈ M := hrud.sdiff_mem hX (hrud.singleton_mem (htr.mem_of_mem hX hx₀X))
    have hAX : A ⊂ X := ⟨fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1,
      fun hsub ↦ (ZFSet.mem_sdiff.mp (hsub hx₀X)).2 (ZFSet.mem_singleton.mpr rfl)⟩
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦
      (∃ u ∈ ZFSet.omega, ZFSet.pair u x ∈ f ∧ ZFSet.pair (insert u u) y ∈ f) ∨
        ((∀ u ∈ ZFSet.omega, ZFSet.pair u x ∉ f) ∧ y = x)
    let h := (X.prod A).sep (fun p ↦ ∃ x ∈ X, ∃ y ∈ A, p = ZFSet.pair x y ∧ R x y)
    have hhM : h ∈ M := sep_graph_mem hM hX hAM (R := R) <|
      ((isDefTerm_const hrud.omega_mem).bex htr <|
        (((isDefTerm_var 0).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hfM)).and
        ((((isDefTerm_var 0).succ hM).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hfM))).or
      (((isDefTerm_const hrud.omega_mem).ball htr <|
        (((isDefTerm_var 0).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hfM)).not).and
        ((isDefTerm_var 0).eq (isDefTerm_var 1)))
    have hcod : ∀ {x y}, ZFSet.pair x y ∈ h → y ∈ A :=
      fun hp ↦ (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hp).1).2
    have hsucc_mem_ω : ∀ {u}, u ∈ ZFSet.omega.{u} → insert u u ∈ ZFSet.omega.{u} := fun hu ↦
      let ⟨k, hk⟩ := mem_omega_iff_exists_nat.mp hu
      hk ▸ mem_omega_iff_exists_nat.mpr ⟨k + 1, insert_natCast_toZFSet k⟩
    have hbij : ZFSet.IsZFBijection X A h := by
      refine ⟨⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hxX ↦ ?_⟩,
        fun x₁ hx₁ x₂ hx₂ y h₁ h₂ ↦ ?_, fun y hyA ↦ ?_⟩
      · by_cases hex : ∃ u ∈ ZFSet.omega, ZFSet.pair u x ∈ f
        · obtain ⟨u, huω, hux⟩ := hex; have hu1ω := hsucc_mem_ω huω
          obtain ⟨y, hu1y, huniq⟩ := hf.1.2 (insert u u) hu1ω
          have hyA : y ∈ A := ZFSet.mem_sdiff.mpr ⟨(ZFSet.pair_mem_prod.mp (hf.1.1 hu1y)).2,
            fun hy0 ↦ ZFSet.notMem_empty u ((hf.2 _ hu1ω ∅ h0ω x₀
              (ZFSet.mem_singleton.mp hy0 ▸ hu1y) hx₀f) ▸ ZFSet.mem_insert u u)⟩
          refine ⟨y, (mem_sep_pair_iff hxX hyA).mpr (Or.inl ⟨u, huω, hux, hu1y⟩), fun y' hy' ↦ ?_⟩
          rcases (mem_sep_pair_iff hxX (hcod hy')).mp hy' with ⟨u', hu'ω, hu'x, hu'1y'⟩ | ⟨hno, _⟩
          exacts [huniq y' (hf.2 u' hu'ω u huω x hu'x hux ▸ hu'1y'), (hno u huω hux).elim]
        · push Not at hex
          have hxA : x ∈ A := ZFSet.mem_sdiff.mpr ⟨hxX, fun hx0 ↦
            hex ∅ h0ω (ZFSet.mem_singleton.mp hx0 ▸ hx₀f)⟩
          refine ⟨x, (mem_sep_pair_iff hxX hxA).mpr (Or.inr ⟨hex, rfl⟩), fun y' hy' ↦ ?_⟩
          rcases (mem_sep_pair_iff hxX (hcod hy')).mp hy' with ⟨u, huω, hux, _⟩ | ⟨_, rfl⟩
          exacts [(hex u huω hux).elim, rfl]
      · rcases (mem_sep_pair_iff hx₁ (hcod h₁)).mp h₁ with
            ⟨u₁, hu₁ω, hu₁x₁, hu₁y⟩ | ⟨hno₁, rfl⟩ <;>
          rcases (mem_sep_pair_iff hx₂ (hcod h₁)).mp h₂ with
            ⟨u₂, hu₂ω, hu₂x₂, hu₂y⟩ | ⟨hno₂, rfl⟩
        · have hinsEq := hf.2 _ (hsucc_mem_ω hu₁ω) _ (hsucc_mem_ω hu₂ω) y hu₁y hu₂y
          obtain ⟨k₁, rfl⟩ := mem_omega_iff_exists_nat.mp hu₁ω
          obtain ⟨k₂, rfl⟩ := mem_omega_iff_exists_nat.mp hu₂ω
          exact (hf.1.2 _ hu₁ω).unique hu₁x₁ ((ZFClass.insert_self_inj_of_isOrdinal
            (ZFSet.isOrdinal_toZFSet _) (ZFSet.isOrdinal_toZFSet _) hinsEq) ▸ hu₂x₂)
        · exact (hno₂ _ (hsucc_mem_ω hu₁ω) hu₁y).elim
        · exact (hno₁ _ (hsucc_mem_ω hu₂ω) hu₂y).elim
        · rfl
      · have hyX := (ZFSet.mem_sdiff.mp hyA).1
        have hyne : y ≠ x₀ := fun h0 ↦ (ZFSet.mem_sdiff.mp hyA).2 (ZFSet.mem_singleton.mpr h0)
        by_cases hex : ∃ w ∈ ZFSet.omega, ZFSet.pair w y ∈ f
        · obtain ⟨w, hwω, hwy⟩ := hex; obtain ⟨k, rfl⟩ := mem_omega_iff_exists_nat.mp hwω
          rcases k with _ | k
          · rw [Nat.cast_zero, Ordinal.toZFSet_zero] at hwy
            exact (hyne ((hf.1.2 ∅ h0ω).unique hwy hx₀f)).elim
          · have hkω : (k : Ordinal.{u}).toZFSet ∈ ZFSet.omega :=
              mem_omega_iff_exists_nat.mpr ⟨k, rfl⟩
            obtain ⟨x, hkx, _⟩ := hf.1.2 _ hkω
            have hxX := (ZFSet.pair_mem_prod.mp (hf.1.1 hkx)).2
            rw [← insert_natCast_toZFSet k] at hwy
            exact ⟨x, hxX, (mem_sep_pair_iff hxX hyA).mpr (Or.inl ⟨_, hkω, hkx, hwy⟩)⟩
        · push Not at hex; exact ⟨y, hyX, (mem_sep_pair_iff hyX hyA).mpr (Or.inr ⟨hex, rfl⟩)⟩
    exact (cardLT_iff.mp (hall A hAM hAX)).2 ((equipotent_iff.mpr ⟨h, hhM, hbij⟩).symm hM hX hAM)

theorem cardLT_sdiff_of_isZFDedekindFinite (hM : M.IsZFModel) (hX : X ∈ M) (hS : S ∈ M)
    (hded : IsZFDedekindFinite M X) (hne : (S ∩ X).Nonempty) : CardLT M (X \ S) X :=
  let ⟨_, hc⟩ := hne
  (isZFDedekindFinite_iff_forall_ssubset_cardLT hM hX).mp hded (X \ S)
    (hM.isRudimentaryClosed.sdiff_mem hX hS) ⟨fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1, fun hsub ↦
      (ZFSet.mem_sdiff.mp (hsub (ZFSet.mem_inter.mp hc).2)).2 (ZFSet.mem_inter.mp hc).1⟩

theorem cardLT_sdiff_singleton_of_isZFDedekindFinite (hM : M.IsZFModel) (hX : X ∈ M)
    (hded : IsZFDedekindFinite M X) (hc : c ∈ X) : CardLT M (X \ {c}) X :=
  cardLT_sdiff_of_isZFDedekindFinite hM hX
    (hM.isRudimentaryClosed.singleton_mem (hM.isTransitiveClass.mem_of_mem hX hc)) hded
    ⟨c, ZFSet.mem_inter.mpr ⟨ZFSet.mem_singleton.mpr rfl, hc⟩⟩

/-! ### 6. Disjoint Indexed Families, `AC` / `AC_fin` Characterizations, and Hartogs Families -/

private lemma empty_notMem_zfRange (hfam : ZFSet.IsFunc I U fam)
    (hne : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) : (∅ : ZFSet.{u}) ∉ zfRange fam :=
  fun h0 ↦ let ⟨i, hi0⟩ := mem_zfRange.mp h0
    hne i (ZFSet.pair_mem_prod.mp (hfam.1 hi0)).1 ∅ hi0 rfl

private lemma indexed_choice_of_hasChoiceFunc_zfRange (hM : M.IsZFModel)
    (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hc : HasChoiceFunc M (zfRange fam)) :
    ∃ g ∈ M, ZFSet.IsFunc I (zfRange fam).sUnion g ∧
      ∀ i ∈ I, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  have hRM := zfRange_mem hM hfamM; have hfamR := isFunc_zfRange_of_isFunc hfam
  obtain ⟨c, hcM, hcfn, hcmem⟩ := hasChoiceFunc_iff.mp hc
  refine ⟨ZFClass.zfComp I (zfRange fam).sUnion fam c,
    hM.zfComp_mem hIM hRM (hM.isRudimentaryClosed.sUnion_mem hRM) hfamM hcM hfamR.1,
    ZFClass.zfComp_isFunc hfamR hcfn, fun i hi A y hiA hiy ↦ ?_⟩
  obtain ⟨_, i', A', y', hp, hi'A', hA'y'⟩ := ZFClass.mem_zfComp_iff.mp hiy
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
  exact ((hfam.2 i hi).unique hi'A' hiA) ▸ hcmem A' (mem_zfRange.mpr ⟨i, hi'A'⟩) y hA'y'

private lemma pairwise_disjoint_zfRange (hfam : ZFSet.IsFunc I U fam)
    (hpdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) :
    ∀ A ∈ zfRange fam, ∀ B ∈ zfRange fam, A ≠ B → A ∩ B = ∅ := by
  intro A hA B hB hAB
  obtain ⟨i, hiA⟩ := mem_zfRange.mp hA; obtain ⟨j, hjB⟩ := mem_zfRange.mp hB
  have hiI := (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1
  have hjI := (ZFSet.pair_mem_prod.mp (hfam.1 hjB)).1
  exact hpdisj i hiI j hjI (fun hij ↦ hAB ((hfam.2 i hiI).unique hiA (hij ▸ hjB))) A B hiA hjB

theorem exists_indexed_choice_of_satisfiesChoice (hM : M.IsZFModel) (hAC : M.SatisfiesChoice)
    (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hne : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) :
    ∃ g ∈ M, ZFSet.IsFunc I (zfRange fam).sUnion g ∧
      ∀ i ∈ I, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A :=
  indexed_choice_of_hasChoiceFunc_zfRange hM hIM hfamM hfam
    (satisfiesChoice_iff_forall_hasChoiceFunc.mp hAC _ (zfRange_mem hM hfamM)
      (empty_notMem_zfRange hfam hne))

theorem exists_indexed_choice_of_satisfiesACFin (hM : M.IsZFModel) (hAC : SatisfiesACFin M)
    (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hne : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) :
    ∃ g ∈ M, ZFSet.IsFunc I (zfRange fam).sUnion g ∧
      ∀ i ∈ I, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A :=
  indexed_choice_of_hasChoiceFunc_zfRange hM hIM hfamM hfam <|
    satisfiesACFin_iff.mp hAC _ (zfRange_mem hM hfamM) (empty_notMem_zfRange hfam hne)
      fun A hAR ↦ let ⟨i, hiA⟩ := mem_zfRange.mp hAR
        hfin i (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1 A hiA

private lemma disjointify_family_in_M (hM : M.IsZFModel) (hxM : x ∈ M)
    (h0x : (∅ : ZFSet.{u}) ∉ x) :
    ∃ U ∈ M, ∃ fam ∈ M, ZFSet.IsFunc x U fam ∧ (∀ a ∈ x, ZFSet.pair a (a.prod {a}) ∈ fam) ∧
      (∀ i ∈ x, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) ∧
      (∀ i ∈ x, ∀ j ∈ x, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let U := (x.sUnion.prod x).powerset.sep (· ∈ M)
  have hUM : U ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem (hrud.sUnion_mem hxM) hxM)
  have hprod_mem_U : ∀ a ∈ x, a.prod {a} ∈ U := fun a ha ↦ ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_powerset.mpr fun q hq ↦ let ⟨z, hza, b, hb, hqEq⟩ := ZFSet.mem_prod.mp hq
        hqEq ▸ ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_sUnion.mpr ⟨a, ha, hza⟩, ZFSet.mem_singleton.mp hb ▸ ha⟩,
      hrud.prod_mem (htr.mem_of_mem hxM ha) (hrud.singleton_mem (htr.mem_of_mem hxM ha))⟩
  have hdefPS : IsDefTerm M 1 (fun xs ↦ (xs 0).1.prod {(xs 0).1}) :=
    ⟨fun xs ↦ hrud.prod_mem (xs 0).2 (hrud.singleton_mem (xs 0).2),
      htr.isDef_eq_of_mem_iff (Q := fun xs q ↦ ∃ z ∈ (xs 0).1, q = ZFSet.pair z (xs 0).1)
        (fun xs ↦ hrud.prod_mem (xs 0).2 (hrud.singleton_mem (xs 0).2))
        ((isDefTerm_var 1).bex htr <| (isDefTerm_var 1).eq ((isDefTerm_var 0).pair hM
          (isDefTerm_var 2))) fun _ _ ↦ ⟨fun hq ↦
            let ⟨z, hza, _, hb, hqEq⟩ := ZFSet.mem_prod.mp hq
            ⟨z, hza, hqEq.trans (congrArg (ZFSet.pair z) (ZFSet.mem_singleton.mp hb))⟩,
          fun ⟨z, hza, hq⟩ ↦ hq ▸ ZFSet.pair_mem_prod.mpr ⟨hza, ZFSet.mem_singleton.mpr rfl⟩⟩⟩
  obtain ⟨fam, hfamM, hfamFn, hfam_iff⟩ :=
    exists_func_of_isDefTerm hM hxM hUM hdefPS fun a ha ↦ hprod_mem_U a.1 ha
  refine ⟨U, hUM, fam, hfamM, hfamFn,
    fun a ha ↦ (hfam_iff ⟨a, htr.mem_of_mem hxM ha⟩ ha _).mpr rfl,
    fun a ha A hA h0 ↦ ?_, fun i hi j hj hij A B hiA hjB ↦ ?_⟩
  · rw [(hfam_iff ⟨a, htr.mem_of_mem hxM ha⟩ ha A).mp hA] at h0
    obtain ⟨z, hza⟩ := (ZFSet.eq_empty_or_nonempty a).resolve_left (fun ha0 ↦ h0x (ha0 ▸ ha))
    exact ZFSet.notMem_empty (ZFSet.pair z a)
      (h0 ▸ ZFSet.pair_mem_prod.mpr ⟨hza, ZFSet.mem_singleton.mpr rfl⟩)
  · rw [(hfam_iff ⟨i, htr.mem_of_mem hxM hi⟩ hi A).mp hiA,
      (hfam_iff ⟨j, htr.mem_of_mem hxM hj⟩ hj B).mp hjB]
    ext q; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hq₁, hq₂⟩
    obtain ⟨_, _, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp hq₁
    obtain ⟨_, _, b₂, hb₂, hp⟩ := ZFSet.mem_prod.mp hq₂
    exact hij ((ZFSet.mem_singleton.mp hb₁).symm.trans
      ((ZFSet.pair_injective hp).2.trans (ZFSet.mem_singleton.mp hb₂)))

private lemma hasChoiceFunc_of_disjointified_choice (hM : M.IsZFModel) (hxM : x ∈ M)
    {fam g : ZFSet.{u}} (hgM : g ∈ M) (hg : ZFSet.IsFunc x (zfRange fam).sUnion g)
    (hmem : ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ g → y ∈ a.prod {a}) : HasChoiceFunc M x := by
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun a z ↦ ZFSet.pair a (ZFSet.pair z a) ∈ g
  let c := (x.prod x.sUnion).sep (fun p ↦ ∃ a ∈ x, ∃ z ∈ x.sUnion, p = ZFSet.pair a z ∧ R a z)
  have hcM : c ∈ M := sep_graph_mem hM hxM (hM.isRudimentaryClosed.sUnion_mem hxM) (R := R) <|
    ((isDefTerm_var 1).pair hM ((isDefTerm_var 0).pair hM (isDefTerm_var 1))).mem
      (isDefTerm_const hgM)
  refine hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun a ha ↦ ?_⟩,
    fun a ha z haz ↦ (ZFSet.pair_mem_prod.mp (hmem a ha _ ((mem_sep_pair_iff (R := R) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp haz).1).2).mp haz))).1⟩
  obtain ⟨q, haq, huniq⟩ := hg.2 a ha
  obtain ⟨z, hza, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hmem a ha q haq)
  rw [ZFSet.mem_singleton.mp hb] at haq huniq
  refine ⟨z, (mem_sep_pair_iff (R := R) ha (ZFSet.mem_sUnion.mpr ⟨a, ha, hza⟩)).mpr haq,
    fun z' hz' ↦ (ZFSet.pair_injective (huniq _ ((mem_sep_pair_iff (R := R) ha
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hz').1).2).mp hz'))).1⟩

theorem satisfiesChoice_iff_forall_disjoint_family (hM : M.IsZFModel) :
    M.SatisfiesChoice ↔
      ∀ I ∈ M, ∀ U, ∀ fam ∈ M, ZFSet.IsFunc I U fam →
        (∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ g ∈ M, ZFSet.IsFunc I (zfRange fam).sUnion g ∧
          ∀ i ∈ I, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  refine ⟨fun hAC I hIM U fam hfamM hfam hne _ ↦
    exists_indexed_choice_of_satisfiesChoice hM hAC hIM hfamM hfam hne, fun hdisj ↦ ?_⟩
  rw [satisfiesChoice_iff_forall_hasChoiceFunc]; intro x hxM h0x
  obtain ⟨U, _, fam, hfamM, hfam, hpair, hne, hpdisj⟩ := disjointify_family_in_M hM hxM h0x
  obtain ⟨g, hgM, hg, hgmem⟩ := hdisj x hxM U fam hfamM hfam hne hpdisj
  exact hasChoiceFunc_of_disjointified_choice hM hxM hgM hg fun a ha y hay ↦
    hgmem a ha (a.prod {a}) y (hpair a ha) hay

theorem satisfiesACFin_iff_forall_disjoint_family (hM : M.IsZFModel) :
    SatisfiesACFin M ↔
      ∀ I ∈ M, ∀ U, ∀ fam ∈ M, ZFSet.IsFunc I U fam →
        (∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅) →
        (∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ A B,
          ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
        ∃ g ∈ M, ZFSet.IsFunc I (zfRange fam).sUnion g ∧
          ∀ i ∈ I, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  refine ⟨fun hAC I hIM U fam hfamM hfam hne hfin _ ↦
    exists_indexed_choice_of_satisfiesACFin hM hAC hIM hfamM hfam hne hfin, fun hdisj ↦ ?_⟩
  rw [satisfiesACFin_iff]; intro x hxM h0x hfinx
  obtain ⟨U, _, fam, hfamM, hfam, hpair, hne, hpdisj⟩ := disjointify_family_in_M hM hxM h0x
  have hfinFam : ∀ i ∈ x, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A := fun a ha A haA ↦ by
    rw [(hfam.2 a ha).unique haA (hpair a ha)]; have _ : Finite ↥a := hfinx a ha
    refine Finite.of_surjective (fun z : ↥a ↦ (⟨ZFSet.pair z.1 a,
      ZFSet.pair_mem_prod.mpr ⟨z.2, ZFSet.mem_singleton.mpr rfl⟩⟩ : ↥(a.prod {a}))) ?_
    rintro ⟨q, hq⟩; obtain ⟨z, hza, b, hb, rfl⟩ := ZFSet.mem_prod.mp hq
    obtain rfl := ZFSet.mem_singleton.mp hb; exact ⟨⟨z, hza⟩, rfl⟩
  obtain ⟨g, hgM, hg, hgmem⟩ := hdisj x hxM U fam hfamM hfam hne hfinFam hpdisj
  exact hasChoiceFunc_of_disjointified_choice hM hxM hgM hg fun a ha y hay ↦
    hgmem a ha (a.prod {a}) y (hpair a ha) hay

theorem satisfiesChoice_iff_forall_disjoint_set (hM : M.IsZFModel) :
    M.SatisfiesChoice ↔
      ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
        (∀ a ∈ x, ∀ b ∈ x, a ≠ b → a ∩ b = ∅) → HasChoiceFunc M x := by
  refine ⟨fun hAC x hxM h0x _ ↦
    satisfiesChoice_iff_forall_hasChoiceFunc.mp hAC x hxM h0x, fun hset ↦ ?_⟩
  rw [satisfiesChoice_iff_forall_disjoint_family hM]; intro I hIM U fam hfamM hfam hne hpdisj
  exact indexed_choice_of_hasChoiceFunc_zfRange hM hIM hfamM hfam
    (hset _ (zfRange_mem hM hfamM) (empty_notMem_zfRange hfam hne)
      (pairwise_disjoint_zfRange hfam hpdisj))

theorem satisfiesACFin_iff_forall_disjoint_set (hM : M.IsZFModel) :
    SatisfiesACFin M ↔
      ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x → (∀ a ∈ x, Finite ↥a) →
        (∀ a ∈ x, ∀ b ∈ x, a ≠ b → a ∩ b = ∅) → HasChoiceFunc M x := by
  refine ⟨fun hAC x hxM h0x hfin _ ↦ satisfiesACFin_iff.mp hAC x hxM h0x hfin, fun hset ↦ ?_⟩
  rw [satisfiesACFin_iff_forall_disjoint_family hM]; intro I hIM U fam hfamM hfam hne hfin hpdisj
  exact indexed_choice_of_hasChoiceFunc_zfRange hM hIM hfamM hfam
    (hset _ (zfRange_mem hM hfamM) (empty_notMem_zfRange hfam hne)
      (fun A hAR ↦ let ⟨i, hiA⟩ := mem_zfRange.mp hAR
        hfin i (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1 A hiA)
      (pairwise_disjoint_zfRange hfam hpdisj))

/-! ### 7. Canonical Nonzero Hartogs Surjection-Free Ordinals and Disjoint Families -/

/-- Least nonzero ordinal in `M` onto which `X` admits no internal surjection in `M`. -/
noncomputable def hartogsNoSurjOrd (M : ZFClass.{u}) (X : ZFSet.{u}) : Ordinal.{u} :=
  sInf {η : Ordinal.{u} | η.toZFSet ∈ M ∧ η ≠ 0 ∧ ¬ ∃ g ∈ M, IsZFSurjection X η.toZFSet g}
theorem hartogsNoSurjOrd_def (M : ZFClass.{u}) (X : ZFSet.{u}) : hartogsNoSurjOrd M X =
    sInf {η : Ordinal.{u} | η.toZFSet ∈ M ∧ η ≠ 0 ∧ ¬ ∃ g ∈ M, IsZFSurjection X η.toZFSet g} := by
  rfl

private lemma hartogsNoSurjSet_nonempty (hM : M.IsZFModel) (hX : X ∈ M) :
    {η : Ordinal.{u} | η.toZFSet ∈ M ∧ η ≠ 0 ∧
      ¬ ∃ g ∈ M, IsZFSurjection X η.toZFSet g}.Nonempty := by
  let htr := hM.isTransitiveClass; let P := X.powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset X hX
  obtain ⟨η, hηM, hnoInj⟩ := hM.exists_hartogs_ord hPM
  refine ⟨η, hηM, fun h0 ↦ hnoInj ⟨∅, hM.isRudimentaryClosed.empty_mem,
    by simpa [h0, Ordinal.toZFSet_zero] using ZFSet.isZFInjection_empty P⟩, ?_⟩
  rintro ⟨g, hgM, hg, hsurj⟩
  have hdefFib : IsDefTerm M 1 (fun xs ↦ X.sep (fun x ↦ ZFSet.pair x (xs 0).1 ∈ g)) :=
    (isDefTerm_const hX).sep hM (((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem
      (isDefTerm_const hgM))
  obtain ⟨inj, hinjM, hinjFn, hinj_iff⟩ := exists_func_of_isDefTerm hM hηM hPM hdefFib
    fun α _ ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hdefFib.1 ![α]⟩
  refine hnoInj ⟨inj, hinjM, hinjFn, fun α₁ hα₁ α₂ hα₂ F h₁ h₂ ↦ ?_⟩
  have hEq := ((hinj_iff ⟨α₁, htr.mem_of_mem hηM hα₁⟩ hα₁ F).mp h₁).symm.trans
    ((hinj_iff ⟨α₂, htr.mem_of_mem hηM hα₂⟩ hα₂ F).mp h₂)
  simp only [Matrix.cons_val_zero] at hEq
  obtain ⟨x, hxX, hxα₁⟩ := hsurj α₁ hα₁
  have hxmem : x ∈ X.sep (fun z ↦ ZFSet.pair z α₂ ∈ g) := hEq ▸ ZFSet.mem_sep.mpr ⟨hxX, hxα₁⟩
  exact (hg.2 x hxX).unique hxα₁ (ZFSet.mem_sep.mp hxmem).2

theorem hartogsNoSurjOrd_mem_spec (hM : M.IsZFModel) (hX : X ∈ M) :
    (hartogsNoSurjOrd M X).toZFSet ∈ M ∧ hartogsNoSurjOrd M X ≠ 0 ∧
      ¬ ∃ g ∈ M, IsZFSurjection X (hartogsNoSurjOrd M X).toZFSet g :=
  hartogsNoSurjOrd_def M X ▸ csInf_mem (hartogsNoSurjSet_nonempty hM hX)

theorem hartogsNoSurjOrd_toZFSet_mem (hM : M.IsZFModel) (hX : X ∈ M) :
    (hartogsNoSurjOrd M X).toZFSet ∈ M := (hartogsNoSurjOrd_mem_spec hM hX).1
theorem hartogsNoSurjOrd_ne_zero (hM : M.IsZFModel) (hX : X ∈ M) :
    hartogsNoSurjOrd M X ≠ 0 := (hartogsNoSurjOrd_mem_spec hM hX).2.1
theorem not_exists_isZFSurjection_hartogsNoSurjOrd (hM : M.IsZFModel) (hX : X ∈ M) :
    ¬ ∃ g ∈ M, IsZFSurjection X (hartogsNoSurjOrd M X).toZFSet g :=
  (hartogsNoSurjOrd_mem_spec hM hX).2.2

theorem exists_isZFSurjection_of_lt_hartogsNoSurjOrd (hM : M.IsZFModel) (hX : X ∈ M)
    {β : Ordinal.{u}} (hβ0 : β ≠ 0) (hlt : β < hartogsNoSurjOrd M X) :
    ∃ g ∈ M, IsZFSurjection X β.toZFSet g := by_contra fun hno ↦ not_lt_of_ge
  (hartogsNoSurjOrd_def M X ▸ csInf_le'
    ⟨hM.toZFSet_mem_of_le (hartogsNoSurjOrd_toZFSet_mem hM hX) hlt.le, hβ0, hno⟩) hlt

theorem hartogsNoSurjOrd_eq_ncard_add_one (hM : M.IsZFModel) (hX : X ∈ M) (hfin : Finite ↥X) :
    hartogsNoSurjOrd M X = ((Nat.card ↥X + 1 : ℕ) : Ordinal.{u}) := by
  have _ : Finite ↥X := hfin; let m := Nat.card ↥X
  have hm1_in : ((m + 1 : ℕ) : Ordinal.{u}) ∈
      {η : Ordinal.{u} | η.toZFSet ∈ M ∧ η ≠ 0 ∧ ¬ ∃ g ∈ M, IsZFSurjection X η.toZFSet g} := by
    refine ⟨hM.isRudimentaryClosed.natCast_toZFSet_mem (m + 1),
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), fun ⟨g, _, hg, hsurj⟩ ↦ ?_⟩
    have hcard := Nat.card_le_card_of_surjective (zfFuncToMap hg) fun y ↦
      let ⟨a, haX, hay⟩ := hsurj y.1 y.2; ⟨⟨a, haX⟩, (zfFuncToMap_eq_iff hg ⟨a, haX⟩ y).mpr hay⟩
    have hcardEq : Nat.card ↥(((m + 1 : ℕ) : Ordinal.{u}).toZFSet) = m + 1 :=
      (Nat.card_congr (finEquivNatOrdinalToZFSet (m + 1)).symm).trans (Nat.card_fin (m + 1))
    omega
  refine le_antisymm (hartogsNoSurjOrd_def M X ▸ csInf_le' hm1_in) ?_
  by_contra! hlt
  obtain ⟨k, hkEq⟩ := Ordinal.lt_omega0.mp (hlt.trans (natCast_lt_omega0_ord (m + 1)))
  have hk0 : k ≠ 0 := fun h0 ↦ hartogsNoSurjOrd_ne_zero hM hX (by rw [hkEq, h0, Nat.cast_zero])
  have hkm : k ≤ m := Nat.le_of_lt_succ (Nat.cast_lt.mp (hkEq ▸ hlt))
  let e : Fin m ≃ ↥X := (Finite.equivFin ↥X).symm
  let val : Fin m → ↥((k : Ordinal.{u}).toZFSet) := fun i ↦
    ⟨((min i.1 (k - 1) : ℕ) : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Nat.cast_lt.mpr (lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)))⟩
  have hgM : (ZFSet.range fun i : Fin m ↦ ZFSet.pair (e i).1 (val i).1) ∈ M :=
    hM.isRudimentaryClosed.range_fin_mem fun i ↦ hM.isRudimentaryClosed.pair_mem
      (hM.isTransitiveClass.mem_of_mem hX (e i).2) (hM.isRudimentaryClosed.natCast_toZFSet_mem _)
  obtain ⟨hfn, hiff⟩ := isFunc_fin_range e val
  refine not_exists_isZFSurjection_hartogsNoSurjOrd hM hX ⟨_, hgM, ?_⟩; rw [hkEq]
  refine ⟨hfn, fun b hb ↦ ?_⟩
  obtain ⟨j, hj⟩ := (finEquivNatOrdinalToZFSet k).surjective ⟨b, hb⟩
  let idx : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  exact ⟨(e idx).1, (e idx).2, (hiff idx b).mpr <| by
    dsimp only [val, idx]; rw [Nat.min_eq_left (Nat.le_sub_one_of_lt j.2)]
    exact (congrArg Subtype.val hj : (j.1 : Ordinal.{u}).toZFSet = b).symm⟩

private lemma isDef_isZFSurjection (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ t₃ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) (ht₃ : IsDefTerm M k t₃) :
    ZFClass.IsDef M k (fun xs ↦ IsZFSurjection (t₁ xs) (t₂ xs) (t₃ xs)) :=
  ((ht₁.isFunc hM ht₂ ht₃).and <| ht₂.ball hM.isTransitiveClass <|
    ht₁.lift.bex hM.isTransitiveClass <|
      ((isDefTerm_var 0).pair hM (isDefTerm_var 1)).mem ht₃.lift.lift).congr fun _ ↦
    isZFSurjection_iff.symm

private lemma isDefTerm_hartogsNoSurjOrd_toZFSet (hM : M.IsZFModel) :
    IsDefTerm M 1 (fun xs ↦ (hartogsNoSurjOrd M (xs 0).1).toZFSet) := by
  let noSurj : (Fin 2 → M) → Prop := fun xs ↦
    (xs 0).1.IsOrdinal ∧ (xs 0).1 ≠ ∅ ∧ ¬ ∃ g : M, IsZFSurjection (xs 1).1 (xs 0).1 g.1
  have hdefNoSurj : ZFClass.IsDef M 2 noSurj :=
    (((ZFClass.zfDef_isOrd.toIsDef hM).relabel ![0]).and <|
      ((isDefTerm_var 0).eq (isDefTerm_const hM.isRudimentaryClosed.empty_mem)).not.and <|
      (ZFClass.IsDef.ex (isDef_isZFSurjection hM (isDefTerm_var 2) (isDefTerm_var 1)
        (isDefTerm_var 0))).not).congr fun xs ↦ by change (xs 0).1.IsOrdinal ∧ _ ↔ _; rfl
  refine ⟨fun xs ↦ hartogsNoSurjOrd_toZFSet_mem hM (xs 0).2,
    (hdefNoSurj.and (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 1).imp
      (hdefNoSurj.relabel ![0, 2]).not))).congr fun xs ↦ ?_⟩
  have hmem : (hartogsNoSurjOrd M (xs 1).1).toZFSet.IsOrdinal ∧
      (hartogsNoSurjOrd M (xs 1).1).toZFSet ≠ ∅ ∧
      ¬ ∃ g : M, IsZFSurjection (xs 1).1 (hartogsNoSurjOrd M (xs 1).1).toZFSet g.1 :=
    ⟨ZFSet.isOrdinal_toZFSet _, fun h0 ↦ hartogsNoSurjOrd_ne_zero hM (xs 1).2
        (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm)),
      fun ⟨g, hg⟩ ↦ not_exists_isZFSurjection_hartogsNoSurjOrd hM (xs 1).2 ⟨g.1, g.2, hg⟩⟩
  change _ ↔ (noSurj ![xs 0, xs 1] ∧ ∀ z : M, z.1 ∈ (xs 0).1 → ¬ noSurj ![z, xs 1])
  simp only [noSurj, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hEq ↦ ⟨hEq ▸ hmem, fun z hz ⟨_, hzne0, hzno⟩ ↦ ?_⟩,
    fun ⟨⟨hord, hne0, hno⟩, hmin⟩ ↦ ?_⟩
  · obtain ⟨β, hβlt, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp (hEq ▸ hz)
    obtain ⟨g, hgM, hg⟩ := exists_isZFSurjection_of_lt_hartogsNoSurjOrd hM (xs 1).2
      (fun h0 ↦ hzne0 (by rw [← hβEq, h0, Ordinal.toZFSet_zero])) hβlt
    exact hzno ⟨⟨g, hgM⟩, hβEq ▸ hg⟩
  · obtain ⟨η, hηEq⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hord
    rw [← hηEq] at hne0 hno hmin ⊢
    have hle : hartogsNoSurjOrd M (xs 1).1 ≤ η := hartogsNoSurjOrd_def M (xs 1).1 ▸ csInf_le'
      ⟨hηEq ▸ (xs 0).2, fun h0 ↦ hne0 (by rw [h0, Ordinal.toZFSet_zero]),
        fun ⟨g, hgM, hg⟩ ↦ hno ⟨⟨g, hgM⟩, hg⟩⟩
    refine congrArg Ordinal.toZFSet (le_antisymm ?_ hle); by_contra! hlt
    exact hmin ⟨_, hartogsNoSurjOrd_toZFSet_mem hM (xs 1).2⟩
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hmem

private lemma map_indexed_family_in_M (hM : M.IsZFModel) {fam₀ U₀ : ZFSet.{u}}
    (hIM : I ∈ M) (hfam₀M : fam₀ ∈ M) (hfam₀ : ZFSet.IsFunc I U₀ fam₀)
    {F : (Fin 2 → M) → ZFSet.{u}} (hF : IsDefTerm M 2 F) :
    ∃ fam₁ ∈ M, ZFSet.IsFunc I (zfRange fam₁) fam₁ ∧
      ∀ (i : M), i.1 ∈ I → ∀ (v : M) (w : ZFSet.{u}), ZFSet.pair i.1 v.1 ∈ fam₀ →
        (ZFSet.pair i.1 w ∈ fam₁ ↔ w = F ![i, v]) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let rel : M → M → Prop := fun i q ↦
    ∃ v : M, ZFSet.pair i.1 v.1 ∈ fam₀ ∧ q.1 = ZFSet.pair i.1 (F ![i, v])
  have hdRel : ZFClass.IsDef M 2 (fun xs ↦ rel (xs 0) (xs 1)) := ZFClass.IsDef.ex <|
    (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hfam₀M)).and <|
    (isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (hF.atVars2 1 0))
  obtain ⟨fam₁, hfam₁M, hfam₁_mem⟩ := hdRel.replacement (P := rel) hM.satisfiesReplacement
    hIM fun i hiI ↦ let ⟨v, hiv, hvuniq⟩ := hfam₀.2 i.1 hiI
      let hvM := ZFSet.pair_right_mem htr (htr.mem_of_mem hfam₀M hiv)
      ⟨⟨ZFSet.pair i.1 (F ![i, ⟨v, hvM⟩]), hrud.pair_mem i.2 (hF.1 _)⟩,
        ⟨⟨v, hvM⟩, hiv, rfl⟩, fun q ⟨v', hiv', hq⟩ ↦
          Subtype.ext (hq.trans (congrArg (fun z ↦ ZFSet.pair i.1 (F ![i, z]))
            (Subtype.ext (hvuniq v'.1 hiv'))))⟩
  have hspec : ∀ (i : M), i.1 ∈ I → ∀ (v : M) (w : ZFSet.{u}), ZFSet.pair i.1 v.1 ∈ fam₀ →
      (ZFSet.pair i.1 w ∈ fam₁ ↔ w = F ![i, v]) := fun i hiI v w hiv ↦ by
    rw [hfam₁_mem]; refine ⟨fun ⟨_, i', _, v', hi'v', hq⟩ ↦ ?_,
      fun hwEq ↦ hwEq ▸ ⟨hrud.pair_mem i.2 (hF.1 _), i, hiI, v, hiv, rfl⟩⟩
    obtain ⟨hiEq, hwEq⟩ := ZFSet.pair_injective hq
    have hiSub : i' = i := Subtype.ext hiEq.symm
    rwa [hiSub, show v' = v from Subtype.ext ((hfam₀.2 i.1 hiI).unique (hiSub ▸ hi'v') hiv)]
      at hwEq
  refine ⟨fam₁, hfam₁M, ⟨fun q hq ↦ by
      obtain ⟨_, i, hiI, _, _, hqEq⟩ := (hfam₁_mem q).mp hq
      change q = _ at hqEq; rw [hqEq] at hq ⊢
      exact ZFSet.pair_mem_prod.mpr ⟨hiI, mem_zfRange.mpr ⟨i.1, hq⟩⟩,
    fun i hiI ↦ ?_⟩, hspec⟩
  have hiM := htr.mem_of_mem hIM hiI; obtain ⟨v, hiv, _⟩ := hfam₀.2 i hiI
  have hvM := ZFSet.pair_right_mem htr (htr.mem_of_mem hfam₀M hiv)
  exact ⟨_, (hspec ⟨i, hiM⟩ hiI ⟨v, hvM⟩ _ hiv).mpr rfl,
    fun w hw ↦ (hspec ⟨i, hiM⟩ hiI ⟨v, hvM⟩ w hiv).mp hw⟩

theorem exists_disjoint_wellOrdered_no_surjection_family_avoid (hM : M.IsZFModel)
    {avoid : ZFSet.{u}} (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (havoidM : avoid ∈ M) :
    ∃ famB ∈ M, ∃ famR ∈ M,
      ZFSet.IsFunc I (zfRange famB) famB ∧ ZFSet.IsFunc I (zfRange famR) famR ∧
      (zfRange famB).sUnion ∩ avoid = ∅ ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ B₁ B₂,
        ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅) ∧
      (∀ i ∈ I, ∀ A B R, ZFSet.pair i A ∈ fam → ZFSet.pair i B ∈ famB → ZFSet.pair i R ∈ famR →
        B ≠ ∅ ∧ R ⊆ B.prod B ∧ IsWellOrder ↥B (fun x y ↦ ZFSet.pair x.1 y.1 ∈ R) ∧
        Equipotent M (hartogsNoSurjOrd M A).toZFSet B ∧ ¬ ∃ g ∈ M, IsZFSurjection A B g) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let bTerm : (Fin 2 → M) → ZFSet.{u} := fun xs ↦ ({avoid} : ZFSet.{u}).prod
    (({(xs 0).1} : ZFSet.{u}).prod (hartogsNoSurjOrd M (xs 1).1).toZFSet)
  have htag_iff : ∀ (i H z : ZFSet.{u}),
      z ∈ ({avoid} : ZFSet.{u}).prod (({i} : ZFSet.{u}).prod H) ↔
        ∃ ξ ∈ H, z = ZFSet.pair avoid (ZFSet.pair i ξ) := fun i H z ↦ by
    simp only [ZFSet.mem_prod, ZFSet.mem_singleton]
    exact ⟨by rintro ⟨_, rfl, _, ⟨_, rfl, ξ, hξ, rfl⟩, rfl⟩; exact ⟨ξ, hξ, rfl⟩,
      fun ⟨ξ, hξ, hz⟩ ↦ ⟨avoid, rfl, ZFSet.pair i ξ, ⟨i, rfl, ξ, hξ, rfl⟩, hz⟩⟩
  have hdefH := isDefTerm_hartogsNoSurjOrd_toZFSet hM
  have hbM : ∀ xs, bTerm xs ∈ M := fun xs ↦ hrud.prod_mem (hrud.singleton_mem havoidM)
    (hrud.prod_mem (hrud.singleton_mem (xs 0).2) (hdefH.1 ![xs 1]))
  have hdefBTerm : IsDefTerm M 2 bTerm := ⟨hbM, htr.isDef_eq_of_mem_iff
    (Q := fun xs z ↦ ∃ H : M, H.1 = (hartogsNoSurjOrd M (xs 1).1).toZFSet ∧
      ∃ ξ ∈ H.1, z = ZFSet.pair avoid (ZFSet.pair (xs 0).1 ξ))
    hbM ((ZFClass.IsDef.ex <| (hdefH.2.relabel (![0, 3] : Fin 2 → Fin 4)).and <|
      (isDefTerm_var 0).bex htr (P := fun zs ξ ↦
        (zs 1).1 = ZFSet.pair avoid (ZFSet.pair (zs 2).1 ξ)) <|
        (isDefTerm_var 2).eq ((isDefTerm_const havoidM).pair hM
          ((isDefTerm_var 3).pair hM (isDefTerm_var 0)))).congr fun xs ↦
      exists_congr fun H ↦ by
        rw [show (Matrix.vecCons H xs ∘ (![0, 3] : Fin 2 → Fin 4)) ∘ Fin.succ = ![xs 2] from
          funext fun j ↦ Subsingleton.elim j 0 ▸ rfl]; rfl)
    fun xs z ↦ (htag_iff (xs 0).1 (hartogsNoSurjOrd M (xs 1).1).toZFSet z.1).trans
      ⟨fun ⟨ξ, hξ, hz⟩ ↦ ⟨⟨_, hdefH.1 ![xs 1]⟩, rfl, ξ, hξ, hz⟩,
       fun ⟨_, hH, ξ, hξ, hz⟩ ↦ ⟨ξ, hH ▸ hξ, hz⟩⟩⟩
  obtain ⟨famB, hfamBM, hfamB_func, hfamB_iff⟩ :=
    map_indexed_family_in_M hM hIM hfamM hfam hdefBTerm
  let rTerm : (Fin 2 → M) → ZFSet.{u} := fun xs ↦
    ((xs 1).1.prod (xs 1).1).sep (fun p ↦ ∃ x ∈ (xs 1).1, ∃ y ∈ (xs 1).1,
      p = ZFSet.pair x y ∧ ∃ ξ₁ : M, ∃ ξ₂ : M,
        x = ZFSet.pair avoid (ZFSet.pair (xs 0).1 ξ₁.1) ∧
        y = ZFSet.pair avoid (ZFSet.pair (xs 0).1 ξ₂.1) ∧ ξ₁.1 ∈ ξ₂.1)
  have hdefRTerm : IsDefTerm M 2 rTerm :=
    IsDefTerm.sep hM ⟨fun xs ↦ hrud.prod_mem (xs 1).2 (xs 1).2, htr.isDef_eq_of_mem_iff
      (Q := fun xs p ↦ ∃ x ∈ (xs 1).1, ∃ y ∈ (xs 1).1, p = ZFSet.pair x y)
      (fun xs ↦ hrud.prod_mem (xs 1).2 (xs 1).2) ((isDefTerm_var 2).bex htr <|
        (isDefTerm_var 3).bex htr <| (isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM
          (isDefTerm_var 0))) fun _ _ ↦ ZFSet.mem_prod⟩ <|
      (isDefTerm_var 2).bex htr <| (isDefTerm_var 3).bex htr <|
        ((isDefTerm_var 2).eq ((isDefTerm_var 1).pair hM (isDefTerm_var 0))).and <|
        ZFClass.IsDef.ex <| ZFClass.IsDef.ex <|
          ((isDefTerm_var 3).eq ((isDefTerm_const havoidM).pair hM
            ((isDefTerm_var 5).pair hM (isDefTerm_var 1)))).and <|
          ((isDefTerm_var 2).eq ((isDefTerm_const havoidM).pair hM
            ((isDefTerm_var 5).pair hM (isDefTerm_var 0)))).and (ZFClass.IsDef.of_mem 1 0)
  obtain ⟨famR, hfamRM, hfamR_func, hfamR_iff⟩ :=
    map_indexed_family_in_M hM hIM hfamBM hfamB_func hdefRTerm
  have hBval : ∀ {i A B}, i ∈ I → ZFSet.pair i A ∈ fam → ZFSet.pair i B ∈ famB →
      B = ({avoid} : ZFSet.{u}).prod (({i} : ZFSet.{u}).prod (hartogsNoSurjOrd M A).toZFSet) :=
    fun {i A B} hiI hiA hiB ↦ (hfamB_iff ⟨i, htr.mem_of_mem hIM hiI⟩ hiI
      ⟨A, ZFSet.pair_right_mem htr (htr.mem_of_mem hfamM hiA)⟩ B hiA).mp hiB
  refine ⟨famB, hfamBM, famR, hfamRM, hfamB_func, hfamR_func, ?_, ?_, ?_⟩
  · ext z; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hzU, hzav⟩
    obtain ⟨B, hBR, hzB⟩ := ZFSet.mem_sUnion.mp hzU; obtain ⟨i, hiB⟩ := mem_zfRange.mp hBR
    have hiI := (ZFSet.pair_mem_prod.mp (hfamB_func.1 hiB)).1
    obtain ⟨A, hiA, _⟩ := hfam.2 i hiI
    obtain ⟨ξ, _, rfl⟩ := (htag_iff _ _ z).mp (hBval hiI hiA hiB ▸ hzB)
    exact pair_notMem_left avoid _ hzav
  · intro i hiI j hjI hij B₁ B₂ hiB₁ hiB₂
    obtain ⟨A₁, hiA₁, _⟩ := hfam.2 i hiI; obtain ⟨A₂, hjA₂, _⟩ := hfam.2 j hjI
    ext z; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨hz₁, hz₂⟩
    obtain ⟨ξ₁, _, rfl⟩ := (htag_iff _ _ z).mp (hBval hiI hiA₁ hiB₁ ▸ hz₁)
    obtain ⟨ξ₂, _, hp⟩ := (htag_iff _ _ _).mp (hBval hjI hjA₂ hiB₂ ▸ hz₂)
    exact hij (ZFSet.pair_injective (ZFSet.pair_injective hp).2).1
  · intro i hiI A B R hiA hiB hiR
    have hiM := htr.mem_of_mem hIM hiI
    have hAM := ZFSet.pair_right_mem htr (htr.mem_of_mem hfamM hiA)
    have hBM := ZFSet.pair_right_mem htr (htr.mem_of_mem hfamBM hiB)
    let η := hartogsNoSurjOrd M A; have hηM := hartogsNoSurjOrd_toZFSet_mem hM hAM
    have hBiff : ∀ z, z ∈ B ↔ ∃ ξ ∈ η.toZFSet, z = ZFSet.pair avoid (ZFSet.pair i ξ) :=
      fun z ↦ (hBval hiI hiA hiB) ▸ htag_iff i η.toZFSet z
    obtain ⟨φ, hφM, hφfn, hφiff⟩ := exists_func_of_isDefTerm hM hηM hBM
      ((isDefTerm_const havoidM).pair hM ((isDefTerm_const hiM).pair hM (isDefTerm_var 0)))
      fun ξ hξ ↦ (hBiff _).mpr ⟨ξ.1, hξ, rfl⟩
    have hφ_bij : ZFSet.IsZFBijection η.toZFSet B φ :=
      ⟨hφfn, fun ξ₁ hξ₁ ξ₂ hξ₂ b h₁ h₂ ↦ (ZFSet.pair_injective (ZFSet.pair_injective
        (((hφiff ⟨ξ₁, htr.mem_of_mem hηM hξ₁⟩ hξ₁ b).mp h₁).symm.trans
          ((hφiff ⟨ξ₂, htr.mem_of_mem hηM hξ₂⟩ hξ₂ b).mp h₂))).2).2,
      fun b hbB ↦ let ⟨ξ, hξ, hbEq⟩ := (hBiff b).mp hbB
        ⟨ξ, hξ, (hφiff ⟨ξ, htr.mem_of_mem hηM hξ⟩ hξ b).mpr hbEq⟩⟩
    have hBne : B ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty _ (h0 ▸ (hBiff _).mpr ⟨∅,
      Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (pos_iff_ne_zero.mpr (hartogsNoSurjOrd_ne_zero hM hAM)), rfl⟩)
    have hREq := (hfamR_iff ⟨i, hiM⟩ hiI ⟨B, hBM⟩ R hiB).mp hiR
    let eqv := (equivOfIsZFBijection hφ_bij).symm
    have hRrel : (fun x y : ↥B ↦ ZFSet.pair x.1 y.1 ∈ R) =
        Function.onFun (Subrel (· ∈ ·) (· ∈ η.toZFSet)) eqv := by
      ext x y; rw [hREq]
      simp only [rTerm, Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.mem_sep, Subrel,
        Function.onFun]
      have hpairEq : ∀ z : ↥B, z.1 = ZFSet.pair avoid (ZFSet.pair i (eqv z).1) := fun z ↦
        (hφiff ⟨(eqv z).1, htr.mem_of_mem hηM (eqv z).2⟩ (eqv z).2 z.1).mp <|
          congrArg Subtype.val ((equivOfIsZFBijection hφ_bij).apply_symm_apply z) ▸
            pair_zfFuncToMap_mem hφ_bij.1 (eqv z)
      refine ⟨fun ⟨_, _, _, _, _, hp, ξ₁, ξ₂, hx₁, hy₂, hlt⟩ ↦ ?_, fun hlt ↦
        ⟨ZFSet.pair_mem_prod.mpr ⟨x.2, y.2⟩, x.1, x.2, y.1, y.2, rfl, ⟨_, htr.mem_of_mem hηM
          (eqv x).2⟩, ⟨_, htr.mem_of_mem hηM (eqv y).2⟩, hpairEq x, hpairEq y, hlt⟩⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      have h1 := (ZFSet.pair_injective (ZFSet.pair_injective ((hpairEq x).symm.trans hx₁)).2).2
      have h2 := (ZFSet.pair_injective (ZFSet.pair_injective ((hpairEq y).symm.trans hy₂)).2).2
      change (eqv x).1 ∈ (eqv y).1; rwa [h1, h2]
    have hwoη := (ZFSet.isOrdinal_toZFSet η).isWellOrder
    refine ⟨hBne, hREq ▸ ZFSet.sep_subset, hRrel ▸ eqv.injective.isWellOrder _,
      equipotent_iff.mpr ⟨φ, hφM, hφ_bij⟩, fun ⟨g, hgM, hg, hgsurj⟩ ↦ ?_⟩
    have hφinv_bij := ZFClass.zfInv_isZFBijection hφ_bij
    refine not_exists_isZFSurjection_hartogsNoSurjOrd hM hAM
      ⟨ZFClass.zfComp A η.toZFSet g (ZFClass.zfInv B η.toZFSet φ),
        hM.zfComp_mem hAM hBM hηM hgM (hM.zfInv_mem hηM hBM hφM) hg.1,
        ZFClass.zfComp_isFunc hg hφinv_bij.1, fun ξ hξ ↦
          let ⟨b, hbB, hbξ⟩ := hφinv_bij.2.2 ξ hξ; let ⟨a, haA, hab⟩ := hgsurj b hbB
          ⟨a, haA, ZFClass.mem_zfComp_iff.mpr
            ⟨ZFSet.pair_mem_prod.mpr ⟨haA, hξ⟩, a, b, ξ, rfl, hab, hbξ⟩⟩⟩

theorem exists_disjoint_wellOrdered_no_surjection_family (hM : M.IsZFModel)
    (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam) :
    ∃ famB ∈ M, ∃ famR ∈ M,
      ZFSet.IsFunc I (zfRange famB) famB ∧ ZFSet.IsFunc I (zfRange famR) famR ∧
      (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅ ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ B₁ B₂,
        ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅) ∧
      (∀ i ∈ I, ∀ A B R, ZFSet.pair i A ∈ fam → ZFSet.pair i B ∈ famB → ZFSet.pair i R ∈ famR →
        B ≠ ∅ ∧ R ⊆ B.prod B ∧ IsWellOrder ↥B (fun x y ↦ ZFSet.pair x.1 y.1 ∈ R) ∧
        Equipotent M (hartogsNoSurjOrd M A).toZFSet B ∧ ¬ ∃ g ∈ M, IsZFSurjection A B g) :=
  exists_disjoint_wellOrdered_no_surjection_family_avoid hM hIM hfamM hfam
    (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))

theorem exists_disjoint_finite_wellOrdered_no_surjection_family (hM : M.IsZFModel)
    (hIM : I ∈ M) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc I U fam)
    (hfin : ∀ i ∈ I, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A) :
    ∃ famB ∈ M, ∃ famR ∈ M,
      ZFSet.IsFunc I (zfRange famB) famB ∧ ZFSet.IsFunc I (zfRange famR) famR ∧
      (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅ ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ B₁ B₂,
        ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅) ∧
      (∀ i ∈ I, ∀ A B R, ZFSet.pair i A ∈ fam → ZFSet.pair i B ∈ famB → ZFSet.pair i R ∈ famR →
        B ≠ ∅ ∧ R ⊆ B.prod B ∧ IsWellOrder ↥B (fun x y ↦ ZFSet.pair x.1 y.1 ∈ R) ∧
        Finite ↥B ∧ Nat.card ↥B = Nat.card ↥A + 1 ∧ ¬ ∃ g ∈ M, IsZFSurjection A B g) := by
  obtain ⟨famB, hfamBM, famR, hfamRM, hfB, hfR, hdisjA, hpdisj, hfib⟩ :=
    exists_disjoint_wellOrdered_no_surjection_family hM hIM hfamM hfam
  refine ⟨famB, hfamBM, famR, hfamRM, hfB, hfR, hdisjA, hpdisj,
    fun i hiI A B R hiA hiB hiR ↦ ?_⟩
  obtain ⟨hBne, hRsub, hwo, heqv, hnosurj⟩ := hfib i hiI A B R hiA hiB hiR
  rw [hartogsNoSurjOrd_eq_ncard_add_one hM (ZFSet.pair_right_mem hM.isTransitiveClass
    (hM.isTransitiveClass.mem_of_mem hfamM hiA)) (hfin i hiI A hiA)] at heqv
  exact ⟨hBne, hRsub, hwo, IsZFFinite.finite ⟨Nat.card ↥A + 1, heqv⟩,
    ncard_eq_of_equipotent_natCast heqv, hnosurj⟩

attribute [nolint defsWithUnderscore] IsZFSurjection zfRange IsZFFinite hartogsNoSurjOrd

end Papers.arxiv_2309_06116
