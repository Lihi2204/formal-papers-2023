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

public import Papers.arxiv_2309_06116.ColorDrop
public import Papers.arxiv_2309_06116.WellOrderedGraphs
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Section 4: Proper Colorings, $G_1$, $H_1$, and König's Lemma Equivalences

Graph properties of $G_1(\mathcal{A}, T)$ and $H_1(\mathcal{A}, T)$ (Definition 4.1), Claims
4.3–4.6, and the equivalences `(1) ⇔ (2)–(5)` plus forward implications `(1) ⇒ (6),(7)` of
Theorem 4.2 from Section 4 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh,
*"Distinguishing colorings, proper colorings, and covering properties without the Axiom of
Choice"* (`arXiv:2309.06116`), proved in an arbitrary transitive $\mathsf{ZF}$ model under
standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U fam T T_fn C f V E : ZFSet.{u}} {k : ℕ}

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


/-! ### 1. Graph Properties of $G_1(\mathcal{A}, T)$ and $H_1(\mathcal{A}, T)$ -/

private lemma spine_upair_eq_imp {T T_fn : ZFSet.{u}}
    (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn) {m n : ℕ} {a b c d : ZFSet.{u}}
    (ha : ZFSet.pair (natZF m) a ∈ T_fn) (hb : ZFSet.pair (natZF (m + 1)) b ∈ T_fn)
    (hc : ZFSet.pair (natZF n) c ∈ T_fn) (hd : ZFSet.pair (natZF (n + 1)) d ∈ T_fn)
    (heq : ({a, b} : ZFSet.{u}) = {c, d}) : m = n := by
  rcases upair_eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
  · exact natZF_injective (hT.2 _ (natZF_mem_omega m) _ (natZF_mem_omega n) _ ha hc)
  · have hm := natZF_injective (hT.2 _ (natZF_mem_omega m) _ (natZF_mem_omega _) _ ha (h1 ▸ hd))
    have hn := natZF_injective (hT.2 _ (natZF_mem_omega _) _ (natZF_mem_omega n) _ hb (h2 ▸ hc))
    omega

theorem g1Graph_isZFGraph (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFGraph (g1Verts fam T) (g1Edges fam T_fn) := by
  refine isZFGraph_iff.mpr fun e he ↦ ?_
  rcases mem_g1Edges_iff.mp he with
      ⟨n, hn, t₀, t₁, ht₀, ht₁, rfl⟩ |
      ⟨n, hn, t₀, A, ht₀, hnA, x, hx, rfl⟩ |
      ⟨n, _, A, hnA, x, hx, y, hy, hne, rfl⟩
  · have ht₀T : t₀ ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
    have ht₁T : t₁ ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₁)).2
    refine ⟨t₀, mem_g1Verts_iff.mpr (.inr ht₀T), t₁, mem_g1Verts_iff.mpr (.inr ht₁T),
      fun heq ↦ ?_, rfl⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn
    have hme := natZF_injective (hT.2 _ (natZF_mem_omega m) _
      (natZF_mem_omega (m + 1)) t₀ ht₀ (heq ▸ insert_natZF m ▸ ht₁))
    omega
  · have ht₀T : t₀ ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
    have hxU : x ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hx⟩
    exact ⟨t₀, mem_g1Verts_iff.mpr (.inr ht₀T), x, mem_g1Verts_iff.mpr (.inl hxU),
      fun heq ↦ ZFSet.notMem_empty t₀ (hdisjT ▸ ZFSet.mem_inter.mpr ⟨ht₀T, heq ▸ hxU⟩), rfl⟩
  · have hxU : x ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hx⟩
    have hyU : y ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hy⟩
    exact ⟨x, mem_g1Verts_iff.mpr (.inl hxU), y, mem_g1Verts_iff.mpr (.inl hyU), hne, rfl⟩

theorem h1Graph_isZFGraph (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFGraph (g1Verts fam T) (h1Edges fam T_fn) :=
  isZFGraph_iff.mpr fun e he ↦
    isZFGraph_iff.mp (g1Graph_isZFGraph hT hdisjT) e (h1Edges_subset_g1Edges he)

theorem g1Graph_isZFInfinite (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn) :
    IsZFInfinite (g1Verts fam T) := by
  rw [isZFInfinite_iff]
  have _ : Infinite ↥ZFSet.omega.{u} := omega_infinite
  let toV : ↥ZFSet.omega.{u} → ↥(g1Verts fam T) := fun n ↦
    ⟨(zfFuncToMap hT.1 n).1, mem_g1Verts_iff.mpr (.inr (zfFuncToMap hT.1 n).2)⟩
  refine Infinite.of_injective toV fun n₁ n₂ h ↦ Subtype.ext <|
    hT.2 n₁.1 n₁.2 n₂.1 n₂.2 (toV n₁).1 (pair_zfFuncToMap_mem hT.1 n₁)
      ((congrArg Subtype.val h : (toV n₁).1 = (toV n₂).1) ▸ pair_zfFuncToMap_mem hT.1 n₂)

theorem g1Graph_isZFLocallyFinite (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFLocallyFinite (g1Verts fam T) (g1Edges fam T_fn) := by
  classical
  rw [isZFLocallyFinite_iff]; intro v
  rcases mem_g1Verts_iff.mp v.2 with hvU | hvT
  · obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp hvU
    obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
    have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
    obtain ⟨t, hnt, _⟩ := hT.1.2 n hnω
    have htT : t ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 hnt)).2
    have _ : Finite ↥A := hfin n hnω A hnA
    have hnb : ∀ w ∈ (zfSimpleGraph (g1Verts fam T) (g1Edges fam T_fn)).neighborSet v,
        w.1 = t ∨ w.1 ∈ A := fun w hw ↦ by
      rcases mem_g1Edges_iff.mp (zfSimpleGraph_adj.mp hw).2 with
          ⟨_, _, t₀, t₁, ht₀, ht₁, heq⟩ | ⟨m, hmω, t₀, B, ht₀, hmB, x, hx, heq⟩ |
          ⟨m, hmω, B, hmB, x, hx, y, hy, _, heq⟩
      · rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert v.1 {w.1}) with rfl | rfl
        · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2, hvU⟩)).elim
        · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 ht₁)).2, hvU⟩)).elim
      · have ht₀T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
        have hnot : v.1 ≠ t₀ := fun h ↦ ZFSet.notMem_empty v.1
          (hdisjT ▸ ZFSet.mem_inter.mpr ⟨h ▸ ht₀T, hvU⟩)
        rcases upair_eq_iff.mp heq with ⟨hv_t, _⟩ | ⟨rfl, rfl⟩
        · exact (hnot hv_t).elim
        · have hmEq : m = n := by
            by_contra hne_m
            exact ZFSet.notMem_empty v.1 (hdisj m hmω n hnω hne_m B A hmB hnA ▸
              ZFSet.mem_inter.mpr ⟨hx, hvA⟩)
          exact .inl ((hT.1.2 n hnω).unique (hmEq ▸ ht₀) hnt)
      · have hvB : v.1 ∈ B := by
          rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert v.1 {w.1}) with rfl | rfl <;> assumption
        have hwB : w.1 ∈ B := by
          rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert_of_mem v.1
            (ZFSet.mem_singleton.mpr rfl)) with rfl | rfl <;> assumption
        have hmEq : m = n := by
          by_contra hne_m
          exact ZFSet.notMem_empty v.1 (hdisj m hmω n hnω hne_m B A hmB hnA ▸
            ZFSet.mem_inter.mpr ⟨hvB, hvA⟩)
        exact .inr ((hfam.2 n hnω).unique (hmEq ▸ hmB) hnA ▸ hwB)
    let toOpt : ↥((zfSimpleGraph (g1Verts fam T) (g1Edges fam T_fn)).neighborSet v) →
        Option ↥A := fun w ↦
      if hwt : w.1.1 = t then none
      else some ⟨w.1.1, (hnb w.1 w.2).resolve_left hwt⟩
    refine Set.finite_coe_iff.mp (Finite.of_injective toOpt fun w₁ w₂ h ↦ ?_)
    dsimp only [toOpt] at h
    split_ifs at h with h1 h2
    · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
    · exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥A ↦ q.1) (Option.some.inj h)))
  · obtain ⟨n, hnω, hnv⟩ := hT.2.2 v.1 hvT
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnω
    obtain ⟨A, hkA, _⟩ := hfam.2 (natZF k) (natZF_mem_omega k)
    obtain ⟨t₁, hk1t, _⟩ := hT.1.2 (natZF (k + 1)) (natZF_mem_omega (k + 1))
    have ht_prev : ∀ w, (∃ m : ℕ, m + 1 = k ∧ ZFSet.pair (natZF m) w ∈ T_fn) →
        ∀ w', (∃ m' : ℕ, m' + 1 = k ∧ ZFSet.pair (natZF m') w' ∈ T_fn) → w = w' :=
      fun w ⟨m, hm, hw⟩ w' ⟨m', hm', hw'⟩ ↦
        (hT.1.2 (natZF m) (natZF_mem_omega m)).unique hw ((by omega : m' = m) ▸ hw')
    have _ : Finite ↥A := hfin (natZF k) (natZF_mem_omega k) A hkA
    have hnb : ∀ w ∈ (zfSimpleGraph (g1Verts fam T) (g1Edges fam T_fn)).neighborSet v,
        w.1 = t₁ ∨ (∃ m : ℕ, m + 1 = k ∧ ZFSet.pair (natZF m) w.1 ∈ T_fn) ∨ w.1 ∈ A := by
      intro w hw
      rcases mem_g1Edges_iff.mp (zfSimpleGraph_adj.mp hw).2 with
          ⟨m, hmω, a, b, ha, hb, heq⟩ | ⟨m, hmω, a, B, ha, hmB, x, hx, heq⟩ |
          ⟨m, hmω, B, hmB, x, hx, y, hy, _, heq⟩
      · obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp hmω
        rw [insert_natZF] at hb
        rcases upair_eq_iff.mp heq with ⟨hva, rfl⟩ | ⟨hvb, rfl⟩
        · have hjk := natZF_injective (hT.2.1 _ (natZF_mem_omega k) _ (natZF_mem_omega j)
            _ hnv (hva ▸ ha))
          exact .inl ((hT.1.2 _ (natZF_mem_omega (k + 1))).unique (hjk ▸ hb) hk1t)
        · have hj1k := natZF_injective (hT.2.1 _ (natZF_mem_omega k) _ (natZF_mem_omega (j + 1))
            _ hnv (hvb ▸ hb))
          exact .inr (.inl ⟨j, hj1k.symm, ha⟩)
      · have hxU : x ∈ (zfRange fam).sUnion :=
          ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨m, hmB⟩, hx⟩
        rcases upair_eq_iff.mp heq with ⟨hva, rfl⟩ | ⟨hvx, _⟩
        · have hmk := hT.2.1 _ (natZF_mem_omega k) _ hmω _ hnv (hva ▸ ha)
          exact .inr (.inr ((hfam.2 _ (natZF_mem_omega k)).unique (hmk ▸ hmB) hkA ▸ hx))
        · exact (ZFSet.notMem_empty v.1
            (hdisjT ▸ ZFSet.mem_inter.mpr ⟨hvT, hvx ▸ hxU⟩)).elim
      · have hxU : x ∈ (zfRange fam).sUnion :=
          ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨m, hmB⟩, hx⟩
        have hyU : y ∈ (zfRange fam).sUnion :=
          ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨m, hmB⟩, hy⟩
        have hvU : v.1 ∈ (zfRange fam).sUnion := by
          rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert v.1 {w.1}) with rfl | rfl
          exacts [hxU, hyU]
        exact (ZFSet.notMem_empty v.1 (hdisjT ▸ ZFSet.mem_inter.mpr ⟨hvT, hvU⟩)).elim
    let toSum : ↥((zfSimpleGraph (g1Verts fam T) (g1Edges fam T_fn)).neighborSet v) →
        Bool ⊕ ↥A := fun w ↦
      if _ : w.1.1 = t₁ then .inl true
      else if _ : ∃ m : ℕ, m + 1 = k ∧ ZFSet.pair (natZF m) w.1.1 ∈ T_fn then .inl false
      else .inr ⟨w.1.1, ((hnb w.1 w.2).resolve_left ‹_›).resolve_left ‹_›⟩
    refine Set.finite_coe_iff.mp (Finite.of_injective toSum fun w₁ w₂ h ↦ ?_)
    dsimp only [toSum] at h
    split_ifs at h
    all_goals first
      | exact Subtype.ext (Subtype.ext (‹w₁.1.1 = t₁›.trans ‹w₂.1.1 = t₁›.symm))
      | exact Subtype.ext (Subtype.ext (ht_prev _
          ‹∃ m, m + 1 = k ∧ ZFSet.pair (natZF m) w₁.1.1 ∈ T_fn› _
          ‹∃ m, m + 1 = k ∧ ZFSet.pair (natZF m) w₂.1.1 ∈ T_fn›))
      | exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥A ↦ q.1) (Sum.inr.inj h)))
      | exact False.elim (by cases h)

theorem h1Graph_isZFLocallyFinite (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFLocallyFinite (g1Verts fam T) (h1Edges fam T_fn) := by
  rw [isZFLocallyFinite_iff]; intro v
  exact ((isZFLocallyFinite_iff.mp (g1Graph_isZFLocallyFinite hfam hfin hdisj hT hdisjT))
    v).subset fun w hw ↦ zfSimpleGraph_adj.mpr
      ⟨(zfSimpleGraph_adj.mp hw).1, h1Edges_subset_g1Edges (zfSimpleGraph_adj.mp hw).2⟩

theorem h1Graph_isZFConnected (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFConnected (g1Verts fam T) (h1Edges fam T_fn) := by
  let V := g1Verts fam T; let E := h1Edges fam T_fn
  let t : ℕ → ↥V := fun n ↦ ⟨(zfFuncToMap hT.1 ⟨natZF n, natZF_mem_omega n⟩).1,
    mem_g1Verts_iff.mpr (.inr (zfFuncToMap hT.1 ⟨natZF n, natZF_mem_omega n⟩).2)⟩
  have hreach_t : ∀ n : ℕ, (zfSimpleGraph V E).Reachable (t 0) (t n) := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable (zfSimpleGraph_adj.mpr ⟨fun h ↦ ?_, ?_⟩))
      · have hne := hT.2.1 _ (natZF_mem_omega n) _ (natZF_mem_omega (n + 1)) (t n).1
          (pair_zfFuncToMap_mem hT.1 _) (congrArg Subtype.val h ▸ pair_zfFuncToMap_mem hT.1 _)
        exact absurd (natZF_injective hne) (Nat.ne_of_lt (Nat.lt_succ_self n))
      · exact mem_h1Edges_iff.mpr (.inl ⟨natZF n, natZF_mem_omega n, (t n).1, (t (n + 1)).1,
          pair_zfFuncToMap_mem hT.1 _, insert_natZF n ▸ pair_zfFuncToMap_mem hT.1 _, rfl⟩)
  have hreach_all : ∀ v : ↥V, (zfSimpleGraph V E).Reachable (t 0) v := fun v ↦ by
    rcases mem_g1Verts_iff.mp v.2 with hvU | hvT
    · obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp hvU
      obtain ⟨i, hiA⟩ := mem_zfRange.mp hAR
      obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp (ZFSet.pair_mem_prod.mp (hfam.1 hiA)).1
      refine (hreach_t n).trans
        (SimpleGraph.Adj.reachable (zfSimpleGraph_adj.mpr ⟨fun h ↦ ?_, ?_⟩))
      · exact ZFSet.notMem_empty v.1 (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨congrArg Subtype.val h ▸ (zfFuncToMap hT.1 ⟨natZF n, natZF_mem_omega n⟩).2, hvU⟩)
      · exact mem_h1Edges_iff.mpr (.inr ⟨natZF n, natZF_mem_omega n, (t n).1, A,
          pair_zfFuncToMap_mem hT.1 _, hiA, v.1, hvA, rfl⟩)
    · obtain ⟨i, hi, hiv⟩ := hT.2.2 v.1 hvT
      obtain ⟨n, rfl⟩ := mem_omega_iff_natZF.mp hi
      have htv : t n = v := Subtype.ext (congrArg (fun x : ↥T ↦ x.1)
        ((zfFuncToMap_eq_iff hT.1 ⟨natZF n, natZF_mem_omega n⟩ ⟨v.1, hvT⟩).mpr hiv))
      exact htv ▸ hreach_t n
  rw [isZFConnected_iff, SimpleGraph.connected_iff]
  exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v), ⟨t 0⟩⟩

theorem g1Graph_isZFConnected (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFConnected (g1Verts fam T) (g1Edges fam T_fn) := by
  rw [isZFConnected_iff, SimpleGraph.connected_iff]
  have hc := (isZFConnected_iff.mp (h1Graph_isZFConnected hfam hT hdisjT))
  exact ⟨fun u v ↦ (hc u v).mono fun _ _ hadj ↦ zfSimpleGraph_adj.mpr
    ⟨(zfSimpleGraph_adj.mp hadj).1, h1Edges_subset_g1Edges (zfSimpleGraph_adj.mp hadj).2⟩,
    hc.nonempty⟩

theorem g1Graph_minDegree_ge_of_dvd (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (hdvd : ∀ A ∈ zfRange fam, k ∣ Nat.card ↥A) :
    k ≤ zfMinDegree (g1Verts fam T) (g1Edges fam T_fn) := by
  classical
  let V := g1Verts fam T; let E := g1Edges fam T_fn
  let t0 := (zfFuncToMap hT.1 ⟨natZF 0, natZF_mem_omega 0⟩).1
  have _ : Nonempty ↥V := ⟨⟨t0, mem_g1Verts_iff.mpr (.inr
    (zfFuncToMap hT.1 ⟨natZF 0, natZF_mem_omega 0⟩).2)⟩⟩
  have hlf := g1Graph_isZFLocallyFinite hfam hfin hdisj hT hdisjT
  rw [le_zfMinDegree_iff]; intro v
  have hdeg : ∀ (n A : ZFSet.{u}), n ∈ ZFSet.omega → ZFSet.pair n A ∈ fam →
      Nat.card ↥A ≤ zfDegree V E v → k ≤ zfDegree V E v := fun n A hn hnA hle ↦ by
    have _ : Finite ↥A := hfin n hn A hnA
    obtain ⟨a, ha⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne n hn A hnA)
    have _ : Nonempty ↥A := ⟨⟨a, ha⟩⟩
    exact (Nat.le_of_dvd Nat.card_pos (hdvd A (mem_zfRange.mpr ⟨n, hnA⟩))).trans hle
  have _ : Finite ↥((zfSimpleGraph V E).neighborSet v) :=
    (isZFLocallyFinite_iff.mp hlf v).to_subtype
  rcases mem_g1Verts_iff.mp v.2 with hvU | hvT
  · obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp hvU
    obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
    have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
    obtain ⟨t, hnt, _⟩ := hT.1.2 n hnω
    have htT : t ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 hnt)).2
    have htv : t ≠ v.1 :=
      fun h ↦ ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr ⟨htT, h ▸ hvU⟩)
    let inj : ↥A → ↥((zfSimpleGraph V E).neighborSet v) := fun x ↦
      if hxv : x.1 = v.1 then ⟨⟨t, mem_g1Verts_iff.mpr (.inr htT)⟩, zfSimpleGraph_adj.mpr
        ⟨fun h ↦ htv (congrArg Subtype.val h).symm,
          mem_g1Edges_iff.mpr (.inr (.inl ⟨n, hnω, t, A, hnt, hnA, v.1, hvA, upair_comm _ _⟩))⟩⟩
      else ⟨⟨x.1, mem_g1Verts_iff.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, x.2⟩))⟩,
        zfSimpleGraph_adj.mpr ⟨fun h ↦ hxv (congrArg Subtype.val h).symm,
          mem_g1Edges_iff.mpr (.inr (.inr ⟨n, hnω, A, hnA, v.1, hvA, x.1, x.2,
            fun h ↦ hxv h.symm, rfl⟩))⟩⟩
    have hinj : Function.Injective inj := fun x₁ x₂ h ↦ Subtype.ext <| by
      dsimp only [inj] at h
      split_ifs at h with h1 h2
      · exact h1.trans h2.symm
      · have htEq : t = x₂.1 := congrArg (fun q ↦ q.1.1) h
        exact (ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨htT, htEq ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, x₂.2⟩⟩)).elim
      · have htEq : x₁.1 = t := congrArg (fun q ↦ q.1.1) h
        exact (ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨htT, htEq.symm ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, x₁.2⟩⟩)).elim
      · exact congrArg (fun q ↦ q.1.1) h
    have hle := Nat.card_le_card_of_injective inj hinj
    rw [Nat.card_coe_set_eq, ← zfDegree_apply] at hle
    exact hdeg n A hnω hnA hle
  · obtain ⟨n, hnω, hnv⟩ := hT.2.2 v.1 hvT
    obtain ⟨A, hnA, _⟩ := hfam.2 n hnω
    let inj : ↥A → ↥((zfSimpleGraph V E).neighborSet v) := fun x ↦
      ⟨⟨x.1, mem_g1Verts_iff.mpr (.inl (ZFSet.mem_sUnion.mpr
          ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, x.2⟩))⟩,
        zfSimpleGraph_adj.mpr ⟨fun h ↦ ZFSet.notMem_empty v.1 (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨hvT, (congrArg Subtype.val h).symm ▸ ZFSet.mem_sUnion.mpr
            ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, x.2⟩⟩),
          mem_g1Edges_iff.mpr (.inr (.inl ⟨n, hnω, v.1, A, hnv, hnA, x.1, x.2, rfl⟩))⟩⟩
    have hle := Nat.card_le_card_of_injective inj fun _ _ h ↦
      Subtype.ext (congrArg (fun q ↦ q.1.1) h)
    rw [Nat.card_coe_set_eq, ← zfDegree_apply] at hle
    exact hdeg n A hnω hnA hle

/-! ### 2. Choice-Coloring Statements (`𝒞`, `𝒞_k`, and ILFC Coloring Principles) -/

/-- Statement $\mathcal{C}$: every graph $G_1(\mathcal{A}, T)$ has a chromatic number in `M`. -/
def SatisfiesG1ChromaticNumber (M : ZFClass.{u}) : Prop :=
  ∀ U fam T T_fn : ZFSet.{u}, fam ∈ M → T ∈ M → T_fn ∈ M →
    ZFSet.IsFunc ZFSet.omega U fam →
    (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅ ∧ Finite ↥A) →
    (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
    ZFSet.IsZFBijection ZFSet.omega T T_fn → T ∩ (zfRange fam).sUnion = ∅ →
    HasChromaticNumber M (g1Verts fam T) (g1Edges fam T_fn)

theorem satisfiesG1ChromaticNumber_def (M : ZFClass.{u}) :
    SatisfiesG1ChromaticNumber M = (∀ U fam T T_fn : ZFSet.{u},
      fam ∈ M → T ∈ M → T_fn ∈ M → ZFSet.IsFunc ZFSet.omega U fam →
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅ ∧ Finite ↥A) →
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
      ZFSet.IsZFBijection ZFSet.omega T T_fn → T ∩ (zfRange fam).sUnion = ∅ →
      HasChromaticNumber M (g1Verts fam T) (g1Edges fam T_fn)) := by rfl

@[grind =] theorem satisfiesG1ChromaticNumber_iff : SatisfiesG1ChromaticNumber M ↔
    ∀ U fam T T_fn : ZFSet.{u}, fam ∈ M → T ∈ M → T_fn ∈ M →
      ZFSet.IsFunc ZFSet.omega U fam →
      (∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅ ∧ Finite ↥A) →
      (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
        ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) →
      ZFSet.IsZFBijection ZFSet.omega T T_fn → T ∩ (zfRange fam).sUnion = ∅ →
      HasChromaticNumber M (g1Verts fam T) (g1Edges fam T_fn) := by rfl

/-- Statement $\mathcal{C}_k$: every infinite locally finite connected graph `G` with
$\delta(G) \ge k$ has a chromatic number in `M`. -/
def SatisfiesMinDegChromaticNumber (M : ZFClass.{u}) (k : ℕ) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → k ≤ zfMinDegree V E → HasChromaticNumber M V E

theorem satisfiesMinDegChromaticNumber_def (M : ZFClass.{u}) (k : ℕ) :
    SatisfiesMinDegChromaticNumber M k = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V →
      IsZFLocallyFinite V E → IsZFConnected V E → k ≤ zfMinDegree V E →
      HasChromaticNumber M V E) := by rfl

@[grind =] theorem satisfiesMinDegChromaticNumber_iff :
    SatisfiesMinDegChromaticNumber M k ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V →
      IsZFLocallyFinite V E → IsZFConnected V E → k ≤ zfMinDegree V E →
      HasChromaticNumber M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a chromatic number in `M`. -/
def SatisfiesILFCChromaticNumber (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasChromaticNumber M V E

theorem satisfiesILFCChromaticNumber_def (M : ZFClass.{u}) : SatisfiesILFCChromaticNumber M =
    (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasChromaticNumber M V E) := by rfl

@[grind =] theorem satisfiesILFCChromaticNumber_iff : SatisfiesILFCChromaticNumber M ↔
    ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasChromaticNumber M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a chromatic index in `M`. -/
def SatisfiesILFCChromaticIndex (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasChromaticIndex M V E

theorem satisfiesILFCChromaticIndex_def (M : ZFClass.{u}) : SatisfiesILFCChromaticIndex M =
    (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasChromaticIndex M V E) := by rfl

@[grind =] theorem satisfiesILFCChromaticIndex_iff : SatisfiesILFCChromaticIndex M ↔
    ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
      IsZFConnected V E → HasChromaticIndex M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a distinguishing number in `M`. -/
def SatisfiesILFCDistinguishingNumber (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasDistinguishingNumber M V E

theorem satisfiesILFCDistinguishingNumber_def (M : ZFClass.{u}) :
    SatisfiesILFCDistinguishingNumber M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFInfinite V → IsZFLocallyFinite V E → IsZFConnected V E →
      HasDistinguishingNumber M V E) := by rfl

@[grind =] theorem satisfiesILFCDistinguishingNumber_iff :
    SatisfiesILFCDistinguishingNumber M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFInfinite V → IsZFLocallyFinite V E → IsZFConnected V E →
      HasDistinguishingNumber M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a distinguishing index in `M`. -/
def SatisfiesILFCDistinguishingIndex (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasDistinguishingIndex M V E

theorem satisfiesILFCDistinguishingIndex_def (M : ZFClass.{u}) :
    SatisfiesILFCDistinguishingIndex M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFInfinite V → IsZFLocallyFinite V E → IsZFConnected V E →
      HasDistinguishingIndex M V E) := by rfl

@[grind =] theorem satisfiesILFCDistinguishingIndex_iff :
    SatisfiesILFCDistinguishingIndex M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFInfinite V → IsZFLocallyFinite V E → IsZFConnected V E →
      HasDistinguishingIndex M V E := by rfl

/-! ### 3. Main Non-Colorability Claims and König's Lemma Equivalences -/

private lemma g1_restrictFunc_fiberwise_inj {fam T T_fn C f : ZFSet.{u}}
    (hcol : IsZFProperVertexColoring M (g1Verts fam T) (g1Edges fam T_fn) C f) :
    ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c,
      ZFSet.pair x c ∈ restrictFunc (zfRange fam).sUnion f →
      ¬ ZFSet.pair y c ∈ restrictFunc (zfRange fam).sUnion f := by
  intro i hi A hiA x hx y hy hne c hxc hyc
  have hxU : x ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hx⟩
  have hyU : y ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hy⟩
  exact (isZFProperVertexColoring_iff.mp hcol).2.2.2 x (mem_g1Verts_iff.mpr (.inl hxU))
    y (mem_g1Verts_iff.mpr (.inl hyU))
    (mem_g1Edges_iff.mpr (.inr (.inr ⟨i, hi, A, hiA, x, hx, y, hy, hne, rfl⟩))) c
    (pair_mem_restrictFunc_iff.mp hxc).2 (pair_mem_restrictFunc_iff.mp hyc).2

/-- For any proper vertex coloring `f` of $G_1(\mathcal{A}, T)$ where `fam` has no
partial choice function, the color set `f[\bigcup_{n \in \omega} A_n]` is infinite. -/
theorem g1_colorImage_infinite (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hcol : IsZFProperVertexColoring M (g1Verts fam T) (g1Edges fam T_fn) C f) :
    Infinite ↥(zfRange (restrictFunc (zfRange fam).sUnion f)) := by
  obtain ⟨hCM, hfM, hf, _⟩ := isZFProperVertexColoring_iff.mp hcol
  exact fiberwise_inj_image_infinite hM hfamM hfam hne hdisj hno hCM
    (restrictFunc_mem hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM)) hfM)
    (isFunc_restrictFunc hf fun _ h ↦ mem_g1Verts_iff.mpr (.inl h))
    (g1_restrictFunc_fiberwise_inj hcol)

/-- For any proper vertex coloring `f` of $G_1(\mathcal{A}, T)$ where `fam` has no
partial choice function, the color set `f[\bigcup_{n \in \omega} A_n]` is Dedekind-finite. -/
theorem g1_colorImage_dedekindFinite (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hcol : IsZFProperVertexColoring M (g1Verts fam T) (g1Edges fam T_fn) C f) :
    IsZFDedekindFinite M (zfRange (restrictFunc (zfRange fam).sUnion f)) := by
  obtain ⟨_, hfM, hf, _⟩ := isZFProperVertexColoring_iff.mp hcol
  exact fiberwise_inj_image_dedekindFinite hM hfamM hfam hfin hno
    (restrictFunc_mem hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM)) hfM)
    (isFunc_restrictFunc hf fun _ h ↦ mem_g1Verts_iff.mpr (.inl h))
    (g1_restrictFunc_fiberwise_inj hcol)

/-- When `fam` has no partial choice function in `M`, $G_1(\mathcal{A}, T)$ has no
chromatic number in `M`. -/
theorem g1_not_hasChromaticNumber (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hTFnM : T_fn ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    ¬ HasChromaticNumber M (g1Verts fam T) (g1Edges fam T_fn) := by
  rw [hasChromaticNumber_iff_of_isZFModel hM]
  rintro ⟨C, hCM, hcol, hmin⟩
  obtain ⟨f, hfcol⟩ := isZFProperVertexColorable_iff.mp hcol
  obtain ⟨_, hfM, hf, _⟩ := isZFProperVertexColoring_iff.mp hfcol
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let X := (zfRange fam).sUnion; have hXM : X ∈ M := hrud.sUnion_mem (zfRange_mem hM hfamM)
  let fA := restrictFunc X f; have hfAM : fA ∈ M := restrictFunc_mem hM hXM hfM
  have hfAFn := isFunc_restrictFunc hf fun _ h ↦ mem_g1Verts_iff.mpr (.inl h)
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, h12, h, hhM, hhFn, hhInj, hlt2, _⟩ :=
    fiberwise_inj_drop_three hM hfamM hfam hne hfin hdisj hno hCM hfAM hfAFn
      (g1_restrictFunc_fiberwise_inj hfcol)
  let Rf := zfRange fA; have hRfM : Rf ∈ M := zfRange_mem hM hfAM
  let C₁ := Rf \ {c₂}
  have hc₀M := htr.mem_of_mem hRfM hc₀; have hc₁M := htr.mem_of_mem hRfM hc₁
  have hc₂M := htr.mem_of_mem hRfM hc₂
  have hC₁M : C₁ ∈ M := hrud.sdiff_mem hRfM (hrud.singleton_mem hc₂M)
  have hc₀C₁ : c₀ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₀, fun he ↦ h02 (ZFSet.mem_singleton.mp he)⟩
  have hc₁C₁ : c₁ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₁, fun he ↦ h12 (ZFSet.mem_singleton.mp he)⟩
  obtain ⟨Eω, hEωM, hEω⟩ := exists_evenOmega_mem hM
  let V := g1Verts fam T; have hVM : V ∈ M := g1Verts_mem hM hfamM hTM
  let Rh : ZFSet.{u} → ZFSet.{u} → Prop := fun v c ↦ (v ∈ X ∧ ZFSet.pair v c ∈ h) ∨
    (∃ n ∈ ZFSet.omega, ZFSet.pair n v ∈ T_fn ∧ ((n ∈ Eω ∧ c = c₀) ∨ (n ∉ Eω ∧ c = c₁)))
  let h₁ := (V.prod C₁).sep (fun p ↦ ∃ v ∈ V, ∃ c ∈ C₁, p = ZFSet.pair v c ∧ Rh v c)
  have hh₁M : h₁ ∈ M := sep_graph_mem hM hVM hC₁M (R := Rh) <|
    (((isDefTerm_var 1).mem (isDefTerm_const hXM)).and
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hhM))).or <|
    (isDefTerm_const hrud.omega_mem).bex htr <|
      (((isDefTerm_var 0).pair hM (isDefTerm_var 2)).mem (isDefTerm_const hTFnM)).and <|
      (((isDefTerm_var 0).mem (isDefTerm_const hEωM)).and
        ((isDefTerm_var 1).eq (isDefTerm_const hc₀M))).or
      (((isDefTerm_var 0).mem (isDefTerm_const hEωM)).not.and
        ((isDefTerm_var 1).eq (isDefTerm_const hc₁M)))
  have hsubC : Rf \ {c₀, c₁, c₂} ⊆ C₁ := fun z hz ↦ by
    obtain ⟨hzR, hz3⟩ := ZFSet.mem_sdiff.mp hz
    exact ZFSet.mem_sdiff.mpr ⟨hzR, fun he ↦ hz3 (ZFSet.mem_insert_of_mem _
      (ZFSet.mem_insert_of_mem _ he))⟩
  have hmem_T : ∀ {v n c}, v ∈ T → n ∈ ZFSet.omega → ZFSet.pair n v ∈ T_fn →
      ZFSet.pair v c ∈ h₁ → (n ∈ Eω ∧ c = c₀) ∨ (n ∉ Eω ∧ c = c₁) :=
    fun {v n c} hvT hn hnv hvc ↦ by
      rcases (mem_sep_pair_iff (R := Rh) (mem_g1Verts_iff.mpr (.inr hvT))
        (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hvc).1).2).mp hvc with ⟨hx, _⟩ |
          ⟨n', hn', hn'v, hcases⟩
      · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr ⟨hvT, hx⟩)).elim
      · exact (hT.2.1 n' hn' n hn _ hn'v hnv) ▸ hcases
  have hmem_X : ∀ {v c}, v ∈ X → ZFSet.pair v c ∈ h₁ → ZFSet.pair v c ∈ h :=
    fun {v c} hvX hvc ↦ by
      rcases (mem_sep_pair_iff (R := Rh) (mem_g1Verts_iff.mpr (.inl hvX))
        (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hvc).1).2).mp hvc with ⟨_, hch⟩ |
          ⟨n, _, hnv, _⟩
      · exact hch
      · exact (ZFSet.notMem_empty v (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 hnv)).2, hvX⟩)).elim
  have hh₁Fn : ZFSet.IsFunc V C₁ h₁ := ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun v hv ↦ by
    rcases mem_g1Verts_iff.mp hv with hvX | hvT
    · obtain ⟨c, hvc, huniq⟩ := hhFn.2 v hvX
      refine ⟨c, (mem_sep_pair_iff (R := Rh) hv
        (hsubC (ZFSet.pair_mem_prod.mp (hhFn.1 hvc)).2)).mpr (.inl ⟨hvX, hvc⟩),
        fun c' hc' ↦ huniq c' (hmem_X hvX hc')⟩
    · obtain ⟨n, hn, hnv⟩ := hT.2.2 v hvT
      by_cases hnE : n ∈ Eω
      · refine ⟨c₀, (mem_sep_pair_iff (R := Rh) hv hc₀C₁).mpr
          (.inr ⟨n, hn, hnv, .inl ⟨hnE, rfl⟩⟩), fun c' hc' ↦ ?_⟩
        rcases hmem_T hvT hn hnv hc' with ⟨_, rfl⟩ | ⟨hnot, _⟩
        exacts [rfl, (hnot hnE).elim]
      · refine ⟨c₁, (mem_sep_pair_iff (R := Rh) hv hc₁C₁).mpr
          (.inr ⟨n, hn, hnv, .inr ⟨hnE, rfl⟩⟩), fun c' hc' ↦ ?_⟩
        rcases hmem_T hvT hn hnv hc' with ⟨hE, _⟩ | ⟨_, rfl⟩
        exacts [(hnE hE).elim, rfl]⟩
  have hcol₁ : IsZFProperVertexColoring M V (g1Edges fam T_fn) C₁ h₁ := by
    refine isZFProperVertexColoring_iff.mpr ⟨hC₁M, hh₁M, hh₁Fn, fun u _ v _ he c huc hvc ↦ ?_⟩
    rcases mem_g1Edges_iff.mp he with
        ⟨n, hn, t₀, t₁, ht₀, ht₁, heq⟩ | ⟨n, _, t₀, A, ht₀, hnA, x, hx, heq⟩ |
        ⟨n, hn, A, hnA, x, hx, y, hy, hne, heq⟩
    · obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn; rw [insert_natZF] at ht₁
      have ht₀T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
      have ht₁T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₁)).2
      have hev_step : ∀ {d}, (natZF.{u} m ∈ Eω ∧ d = c₀ ∨ natZF.{u} m ∉ Eω ∧ d = c₁) →
          ¬ (natZF.{u} (m + 1) ∈ Eω ∧ d = c₀ ∨ natZF.{u} (m + 1) ∉ Eω ∧ d = c₁) := by
        intro d hd₁ hd₂
        have hev0 := hEω m; have hev1 := hEω (m + 1); rw [Nat.even_add_one] at hev1
        rcases hd₁ with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;> rcases hd₂ with ⟨h1, hcEq⟩ | ⟨h1, hcEq⟩
        · exact hev1.mp h1 (hev0.mp h0)
        · exact h01 hcEq
        · exact h01 hcEq.symm
        · exact h1 (hev1.mpr (hev0.mpr.mt h0))
      rcases upair_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hev_step (hmem_T ht₀T (natZF_mem_omega m) ht₀ huc)
          (hmem_T ht₁T (natZF_mem_omega (m + 1)) ht₁ hvc)
      · exact hev_step (hmem_T ht₀T (natZF_mem_omega m) ht₀ hvc)
          (hmem_T ht₁T (natZF_mem_omega (m + 1)) ht₁ huc)
    · have ht₀T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
      have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hnA⟩, hx⟩
      have hnot01 : ∀ {z}, z ∈ X → ZFSet.pair z c ∈ h₁ → c ≠ c₀ ∧ c ≠ c₁ := fun hz hzc ↦ by
        have hc3 := (ZFSet.pair_mem_prod.mp (hhFn.1 (hmem_X hz hzc))).2
        have h3 := (ZFSet.mem_sdiff.mp hc3).2
        exact ⟨fun he ↦ h3 (he ▸ ZFSet.mem_insert _ _),
          fun he ↦ h3 (ZFSet.mem_insert_of_mem _ (he ▸ ZFSet.mem_insert _ _))⟩
      rcases upair_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hmem_T ht₀T ‹_› ht₀ huc with ⟨_, rfl⟩ | ⟨_, rfl⟩
        exacts [(hnot01 hxX hvc).1 rfl, (hnot01 hxX hvc).2 rfl]
      · rcases hmem_T ht₀T ‹_› ht₀ hvc with ⟨_, rfl⟩ | ⟨_, rfl⟩
        exacts [(hnot01 hxX huc).1 rfl, (hnot01 hxX huc).2 rfl]
    · have hxX : x ∈ X := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hx⟩
      have hyX : y ∈ X := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hy⟩
      rcases upair_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hhInj n hn A hnA _ hx _ hy hne c (hmem_X hxX huc) (hmem_X hyX hvc)
      · exact hhInj n hn A hnA _ hx _ hy hne c (hmem_X hxX hvc) (hmem_X hyX huc)
  exact not_cardLE_of_cardLT hM hC₁M hCM hlt2
    (hmin C₁ hC₁M (isZFProperVertexColorable_iff.mpr ⟨h₁, hcol₁⟩))

/-- When `fam` has no partial choice function in `M`, $H_1(\mathcal{A}, T)$ has no
chromatic index in `M`. -/
theorem h1_not_hasChromaticIndex (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hTFnM : T_fn ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    ¬ HasChromaticIndex M (g1Verts fam T) (h1Edges fam T_fn) := by
  rw [hasChromaticIndex_iff_of_isZFModel hM]
  rintro ⟨C, hCM, hcol, hmin⟩
  obtain ⟨f, hfcol⟩ := isZFProperEdgeColorable_iff.mp hcol
  obtain ⟨_, hfM, hf, hprop⟩ := isZFProperEdgeColoring_iff.mp hfcol
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Bfam := crossEdgesFam fam T_fn
  have hBfamM : Bfam ∈ M := crossEdgesFam_mem hM hfamM hTFnM
  have hBfamFn := crossEdgesFam_isFunc hfam hT.1
  have hBne := crossEdgesFam_nonempty (T_fn := T_fn) hne
  have hBfin := crossEdgesFam_finite (T_fn := T_fn) hfin
  have hBdisj := crossEdgesFam_disjoint hT.isZFInjection hdisjT
  have hBno :=
    crossEdgesFam_not_hasPartialChoiceFunc hM hfamM hTM hTFnM hfam hT.1 hdisjT hne hdisj hno
  let B := (zfRange Bfam).sUnion
  have hBM : B ∈ M := hrud.sUnion_mem (zfRange_mem hM hBfamM)
  let fB := restrictFunc B f; have hfBM : fB ∈ M := restrictFunc_mem hM hBM hfM
  have hfBFn :=
    isFunc_restrictFunc hf (crossEdgesFam_sUnion_subset_h1Edges (fam := fam) (T_fn := T_fn))
  have hfBInj : ∀ i ∈ ZFSet.omega, ∀ Bi, ZFSet.pair i Bi ∈ Bfam → ∀ e₁ ∈ Bi, ∀ e₂ ∈ Bi,
      e₁ ≠ e₂ → ∀ c, ZFSet.pair e₁ c ∈ fB → ¬ ZFSet.pair e₂ c ∈ fB := by
    intro i hi Bi hiBi e₁ he₁ e₂ he₂ hne_e c hc₁ hc₂
    obtain ⟨_, t, A, hit, _, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiBi
    obtain ⟨x₁, _, rfl⟩ := mem_crossEdgesBlock_iff.mp he₁
    obtain ⟨x₂, _, rfl⟩ := mem_crossEdgesBlock_iff.mp he₂
    have he₁E := crossEdgesFam_sUnion_subset_h1Edges
      (ZFSet.mem_sUnion.mpr ⟨crossEdgesBlock t A, mem_zfRange.mpr ⟨i, hiBi⟩, he₁⟩)
    have he₂E := crossEdgesFam_sUnion_subset_h1Edges
      (ZFSet.mem_sUnion.mpr ⟨crossEdgesBlock t A, mem_zfRange.mpr ⟨i, hiBi⟩, he₂⟩)
    have htV : t ∈ g1Verts fam T :=
      mem_g1Verts_iff.mpr (.inr (ZFSet.pair_mem_prod.mp (hT.1.1 hit)).2)
    exact hprop _ he₁E _ he₂E hne_e ⟨t, htV, ZFSet.mem_insert _ _, ZFSet.mem_insert _ _⟩ c
      (pair_mem_restrictFunc_iff.mp hc₁).2 (pair_mem_restrictFunc_iff.mp hc₂).2
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, h12, h, hhM, hhFn, hhInj, hlt2, _⟩ :=
    fiberwise_inj_drop_three hM hBfamM hBfamFn hBne hBfin hBdisj hBno hCM hfBM hfBFn hfBInj
  let Rf := zfRange fB; have hRfM : Rf ∈ M := zfRange_mem hM hfBM
  let C₁ := Rf \ {c₂}
  have hc₀M := htr.mem_of_mem hRfM hc₀; have hc₁M := htr.mem_of_mem hRfM hc₁
  have hc₂M := htr.mem_of_mem hRfM hc₂
  have hC₁M : C₁ ∈ M := hrud.sdiff_mem hRfM (hrud.singleton_mem hc₂M)
  have hc₀C₁ : c₀ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₀, fun he ↦ h02 (ZFSet.mem_singleton.mp he)⟩
  have hc₁C₁ : c₁ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₁, fun he ↦ h12 (ZFSet.mem_singleton.mp he)⟩
  obtain ⟨Eω, hEωM, hEω⟩ := exists_evenOmega_mem hM
  let H := h1Edges fam T_fn; have hHM : H ∈ M := h1Edges_mem hM hfamM hTFnM
  let Rh₁ : ZFSet.{u} → ZFSet.{u} → Prop := fun e c ↦ (e ∈ B ∧ ZFSet.pair e c ∈ h) ∨
    (e ∉ B ∧ ∃ n ∈ ZFSet.omega, ∃ t₀ ∈ T, ∃ t₁ ∈ T, ZFSet.pair n t₀ ∈ T_fn ∧
      ZFSet.pair (insert n n) t₁ ∈ T_fn ∧ e = ({t₀, t₁} : ZFSet.{u}) ∧
        ((n ∈ Eω ∧ c = c₀) ∨ (n ∉ Eω ∧ c = c₁)))
  let h₁ := (H.prod C₁).sep (fun p ↦ ∃ e ∈ H, ∃ c ∈ C₁, p = ZFSet.pair e c ∧ Rh₁ e c)
  have hh₁M : h₁ ∈ M := sep_graph_mem hM hHM hC₁M (R := Rh₁) <|
    (((isDefTerm_var 1).mem (isDefTerm_const hBM)).and
      (((isDefTerm_var 1).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hhM))).or <|
    ((isDefTerm_var 1).mem (isDefTerm_const hBM)).not.and <|
    (isDefTerm_const hrud.omega_mem).bex htr <| (isDefTerm_const hTM).bex htr <|
      (isDefTerm_const hTM).bex htr <|
      (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_const hTFnM)).and <|
      ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem (isDefTerm_const hTFnM)).and <|
      ((isDefTerm_var 4).eq ((isDefTerm_var 1).upair hM (isDefTerm_var 0))).and <|
      (((isDefTerm_var 2).mem (isDefTerm_const hEωM)).and
        ((isDefTerm_var 3).eq (isDefTerm_const hc₀M))).or
      (((isDefTerm_var 2).mem (isDefTerm_const hEωM)).not.and
        ((isDefTerm_var 3).eq (isDefTerm_const hc₁M)))
  have hsubC : Rf \ {c₀, c₁, c₂} ⊆ C₁ := fun z hz ↦ by
    obtain ⟨hzR, hz3⟩ := ZFSet.mem_sdiff.mp hz
    exact ZFSet.mem_sdiff.mpr ⟨hzR, fun he ↦ hz3 (ZFSet.mem_insert_of_mem _
      (ZFSet.mem_insert_of_mem _ he))⟩
  have hmem_B : ∀ {e c}, e ∈ B → ZFSet.pair e c ∈ h₁ → ZFSet.pair e c ∈ h := fun heB hec ↦ by
    rcases (mem_sep_pair_iff (R := Rh₁) (crossEdgesFam_sUnion_subset_h1Edges heB)
      (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hec).1).2).mp hec with ⟨_, hch⟩ | ⟨hnot, _⟩
    exacts [hch, (hnot heB).elim]
  have hmem_sp : ∀ {e c}, e ∈ H → e ∉ B → ZFSet.pair e c ∈ h₁ →
      ∃ n ∈ ZFSet.omega, ∃ t₀ t₁, ZFSet.pair n t₀ ∈ T_fn ∧ ZFSet.pair (insert n n) t₁ ∈ T_fn ∧
        e = ({t₀, t₁} : ZFSet.{u}) ∧ ((n ∈ Eω ∧ c = c₀) ∨ (n ∉ Eω ∧ c = c₁)) :=
    fun heH henB hec ↦ by
      rcases (mem_sep_pair_iff (R := Rh₁) heH
        (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hec).1).2).mp hec with
          ⟨heB, _⟩ | ⟨_, n, hn, t₀, _, t₁, _, ht₀, ht₁, heq, hc⟩
      exacts [(henB heB).elim, ⟨n, hn, t₀, t₁, ht₀, ht₁, heq, hc⟩]
  have hh₁Fn : ZFSet.IsFunc H C₁ h₁ := ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun e heH ↦ by
    by_cases heB : e ∈ B
    · obtain ⟨c, hec, huniq⟩ := hhFn.2 e heB
      refine ⟨c, (mem_sep_pair_iff (R := Rh₁) heH
        (hsubC (ZFSet.pair_mem_prod.mp (hhFn.1 hec)).2)).mpr (.inl ⟨heB, hec⟩),
        fun c' hc' ↦ huniq c' (hmem_B heB hc')⟩
    · rcases mem_h1Edges_iff.mp heH with
          ⟨n, hn, t₀, t₁, ht₀, ht₁, rfl⟩ | ⟨n, hn, t₀, A, ht₀, hnA, x, hx, rfl⟩
      · have ht₀T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2
        have ht₁T := (ZFSet.pair_mem_prod.mp (hT.1.1 ht₁)).2
        have huniq_n : ∀ n' t₀' t₁', n' ∈ ZFSet.omega → ZFSet.pair n' t₀' ∈ T_fn →
            ZFSet.pair (insert n' n') t₁' ∈ T_fn →
            ({t₀, t₁} : ZFSet.{u}) = {t₀', t₁'} → n = n' := fun n' t₀' t₁' hn' ht₀' ht₁' heq ↦ by
          obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn
          obtain ⟨m', rfl⟩ := mem_omega_iff_natZF.mp hn'
          rw [insert_natZF] at ht₁ ht₁'
          exact congrArg natZF (spine_upair_eq_imp hT.isZFInjection ht₀ ht₁ ht₀' ht₁' heq)
        by_cases hnE : n ∈ Eω
        · refine ⟨c₀, (mem_sep_pair_iff (R := Rh₁) heH hc₀C₁).mpr
            (.inr ⟨heB, n, hn, t₀, ht₀T, t₁, ht₁T, ht₀, ht₁, rfl, .inl ⟨hnE, rfl⟩⟩),
            fun c' hc' ↦ ?_⟩
          obtain ⟨n', hn', t₀', t₁', ht₀', ht₁', heq, hc⟩ := hmem_sp heH heB hc'
          rw [← huniq_n n' t₀' t₁' hn' ht₀' ht₁' heq] at hc
          exact hc.elim (·.2) (fun hnot ↦ (hnot.1 hnE).elim)
        · refine ⟨c₁, (mem_sep_pair_iff (R := Rh₁) heH hc₁C₁).mpr
            (.inr ⟨heB, n, hn, t₀, ht₀T, t₁, ht₁T, ht₀, ht₁, rfl, .inr ⟨hnE, rfl⟩⟩),
            fun c' hc' ↦ ?_⟩
          obtain ⟨n', hn', t₀', t₁', ht₀', ht₁', heq, hc⟩ := hmem_sp heH heB hc'
          rw [← huniq_n n' t₀' t₁' hn' ht₀' ht₁' heq] at hc
          exact hc.elim (fun hE ↦ (hnE hE.1).elim) (·.2)
      · exact (heB (ZFSet.mem_sUnion.mpr ⟨crossEdgesBlock t₀ A, mem_zfRange.mpr
          ⟨n, pair_mem_crossEdgesFam_iff.mpr ⟨hn, t₀, A, ht₀, hnA, rfl⟩⟩,
          mem_crossEdgesBlock_iff.mpr ⟨x, hx, rfl⟩⟩)).elim⟩
  have hcol₁ : IsZFProperEdgeColoring M (g1Verts fam T) H C₁ h₁ := by
    refine isZFProperEdgeColoring_iff.mpr
      ⟨hC₁M, hh₁M, hh₁Fn, fun e₁ he₁ e₂ he₂ hne ⟨v, _, hv₁, hv₂⟩ c hc₁ hc₂ ↦ ?_⟩
    have hnot01 : ∀ {e}, e ∈ B → ZFSet.pair e c ∈ h₁ → c ≠ c₀ ∧ c ≠ c₁ := fun heB hec ↦ by
      have hc3 := (ZFSet.pair_mem_prod.mp (hhFn.1 (hmem_B heB hec))).2
      have h3 := (ZFSet.mem_sdiff.mp hc3).2
      exact ⟨fun he ↦ h3 (he ▸ ZFSet.mem_insert _ _),
        fun he ↦ h3 (ZFSet.mem_insert_of_mem _ (he ▸ ZFSet.mem_insert _ _))⟩
    by_cases h1B : e₁ ∈ B <;> by_cases h2B : e₂ ∈ B
    · obtain ⟨B₁, hB₁R, he₁B₁⟩ := ZFSet.mem_sUnion.mp h1B
      obtain ⟨B₂, hB₂R, he₂B₂⟩ := ZFSet.mem_sUnion.mp h2B
      obtain ⟨i, hiB₁⟩ := mem_zfRange.mp hB₁R; obtain ⟨j, hjB₂⟩ := mem_zfRange.mp hB₂R
      obtain ⟨hiω, t₁, A₁, hit₁, hiA₁, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiB₁
      obtain ⟨hjω, t₂, A₂, hjt₂, hjA₂, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hjB₂
      obtain ⟨x₁, hx₁, rfl⟩ := mem_crossEdgesBlock_iff.mp he₁B₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_crossEdgesBlock_iff.mp he₂B₂
      have hij : i = j := by
        rcases mem_upair_iff.mp hv₁ with rfl | rfl <;> rcases mem_upair_iff.mp hv₂ with h2 | h2
        · exact hT.2.1 i hiω j hjω v hit₁ (h2 ▸ hjt₂)
        · exact (ZFSet.notMem_empty v (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 hit₁)).2,
              ZFSet.mem_sUnion.mpr ⟨A₂, mem_zfRange.mpr ⟨j, hjA₂⟩, h2 ▸ hx₂⟩⟩)).elim
        · exact (ZFSet.notMem_empty v (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨h2.symm ▸ (ZFSet.pair_mem_prod.mp (hT.1.1 hjt₂)).2,
              ZFSet.mem_sUnion.mpr ⟨A₁, mem_zfRange.mpr ⟨i, hiA₁⟩, hx₁⟩⟩)).elim
        · by_contra hne_ij
          exact ZFSet.notMem_empty v (hdisj i hiω j hjω hne_ij A₁ A₂ hiA₁ hjA₂ ▸
            ZFSet.mem_inter.mpr ⟨hx₁, h2 ▸ hx₂⟩)
      subst hij
      have hBEq : crossEdgesBlock t₂ A₂ = crossEdgesBlock t₁ A₁ := by
        rw [(hT.1.2 i hiω).unique hjt₂ hit₁, (hfam.2 i hiω).unique hjA₂ hiA₁]
      exact hhInj i hiω (crossEdgesBlock t₁ A₁) hiB₁ {t₁, x₁} he₁B₁ {t₂, x₂} (hBEq ▸ he₂B₂) hne c
        (hmem_B h1B hc₁) (hmem_B h2B hc₂)
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := hmem_sp he₂ h2B hc₂
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [(hnot01 h1B hc₁).1 rfl, (hnot01 h1B hc₁).2 rfl]
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := hmem_sp he₁ h1B hc₁
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [(hnot01 h2B hc₂).1 rfl, (hnot01 h2B hc₂).2 rfl]
    · obtain ⟨n₁, hn₁, a₁, b₁, ha₁, hb₁, heq₁, hpar₁⟩ := hmem_sp he₁ h1B hc₁
      obtain ⟨n₂, hn₂, a₂, b₂, ha₂, hb₂, heq₂, hpar₂⟩ := hmem_sp he₂ h2B hc₂
      obtain ⟨m₁, rfl⟩ := mem_omega_iff_natZF.mp hn₁
      obtain ⟨m₂, rfl⟩ := mem_omega_iff_natZF.mp hn₂
      rw [insert_natZF] at hb₁ hb₂; subst heq₁; subst heq₂
      have hev1 := hEω m₁; have hev2 := hEω m₂
      have hcontra : m₁ = m₂ + 1 ∨ m₂ = m₁ + 1 → False := fun hm ↦ by
        rcases hpar₁ with ⟨p1, rfl⟩ | ⟨p1, rfl⟩ <;> rcases hpar₂ with ⟨p2, hcEq⟩ | ⟨p2, hcEq⟩
        · have h1 := hev1.mp p1; have h2 := hev2.mp p2
          rcases hm with rfl | rfl
          · exact absurd h2 (Nat.even_add_one.mp h1)
          · exact absurd h1 (Nat.even_add_one.mp h2)
        · exact h01 hcEq
        · exact h01 hcEq.symm
        · have h1 := hev1.mpr.mt p1; have h2 := hev2.mpr.mt p2
          rcases hm with rfl | rfl
          · exact h1 (Nat.even_add_one.mpr h2)
          · exact h2 (Nat.even_add_one.mpr h1)
      rcases mem_upair_iff.mp hv₁ with rfl | rfl <;> rcases mem_upair_iff.mp hv₂ with h2 | h2
      · have hmEq : m₁ = m₂ := natZF_injective (hT.2.1 _ (natZF_mem_omega _)
          _ (natZF_mem_omega _) _ ha₁ (h2 ▸ ha₂))
        exact hne (congrArg₂ (fun a b ↦ ({a, b} : ZFSet.{u})) h2
          ((hT.1.2 _ (natZF_mem_omega (m₂ + 1))).unique (hmEq ▸ hb₁) hb₂))
      · exact hcontra (.inl (natZF_injective (hT.2.1 _ (natZF_mem_omega _)
          _ (natZF_mem_omega _) _ ha₁ (h2 ▸ hb₂))))
      · exact hcontra (.inr (natZF_injective (hT.2.1 _ (natZF_mem_omega _)
          _ (natZF_mem_omega _) _ hb₁ (h2 ▸ ha₂))).symm)
      · have hmEq : m₁ = m₂ := by
          have := natZF_injective (hT.2.1 _ (natZF_mem_omega _)
            _ (natZF_mem_omega _) _ hb₁ (h2 ▸ hb₂))
          omega
        exact hne (congrArg₂ (fun a b ↦ ({a, b} : ZFSet.{u}))
          ((hT.1.2 _ (natZF_mem_omega m₂)).unique (hmEq ▸ ha₁) ha₂) h2)
  exact not_cardLE_of_cardLT hM hC₁M hCM hlt2
    (hmin C₁ hC₁M (isZFProperEdgeColorable_iff.mpr ⟨h₁, hcol₁⟩))

/-- König's lemma implies that every infinite locally finite connected graph in `M` has a
chromatic number in `M`. -/
theorem konig_implies_satisfiesILFCChromaticNumber (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCChromaticNumber M := by
  rw [satisfiesILFCChromaticNumber_iff]; intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasChromaticNumber hM hVM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable hM
      ((satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk)
      hVM hEM hG hinf hlf hconn).2

/-- König's lemma implies that every graph $G_1(\mathcal{A}, T)$ in `M` has a chromatic
number in `M`. -/
theorem konig_implies_satisfiesG1ChromaticNumber (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesG1ChromaticNumber M := by
  rw [satisfiesG1ChromaticNumber_iff]
  intro U fam T T_fn hfamM hTM hTFnM hfam hnf hdisj hT hdisjT
  exact konig_implies_satisfiesILFCChromaticNumber hM hk _ (g1Verts_mem hM hfamM hTM) _
    (g1Edges_mem hM hfamM hTFnM) (g1Graph_isZFGraph hT.isZFInjection hdisjT)
    (g1Graph_isZFInfinite hT.isZFInjection)
    (g1Graph_isZFLocallyFinite hfam (fun i hi A hiA ↦ (hnf i hi A hiA).2) hdisj hT hdisjT)
    (g1Graph_isZFConnected hfam hT hdisjT)

/-- König's lemma implies $\mathcal{C}_k$ in `M`. -/
theorem konig_implies_satisfiesMinDegChromaticNumber (hM : M.IsZFModel) (k : ℕ)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesMinDegChromaticNumber M k := by
  rw [satisfiesMinDegChromaticNumber_iff]; intro V hVM E hEM hG hinf hlf hconn _
  exact konig_implies_satisfiesILFCChromaticNumber hM hk V hVM E hEM hG hinf hlf hconn

/-- König's lemma implies that every infinite locally finite connected graph in `M` has a
chromatic index in `M`. -/
theorem konig_implies_satisfiesILFCChromaticIndex (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCChromaticIndex M := by
  rw [satisfiesILFCChromaticIndex_iff]; intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasChromaticIndex hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable hM
      ((satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk)
      hVM hEM hG hinf hlf hconn).2

/-- König's lemma implies that every infinite locally finite connected graph in `M` has a
distinguishing number in `M`. -/
theorem konig_implies_satisfiesILFCDistinguishingNumber (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCDistinguishingNumber M := by
  rw [satisfiesILFCDistinguishingNumber_iff]; intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasDistinguishingNumber hM hVM
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable hM
      ((satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk)
      hVM hEM hG hinf hlf hconn).2

/-- König's lemma implies that every infinite locally finite connected graph in `M` has a
distinguishing index in `M`. -/
theorem konig_implies_satisfiesILFCDistinguishingIndex (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCDistinguishingIndex M := by
  rw [satisfiesILFCDistinguishingIndex_iff]; intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_infinite_connected_hasDistinguishingIndex hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable hM
      ((satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk)
      hVM hEM hG hinf hlf hconn).2
    hinf hconn

/-- Existence of chromatic numbers for all $G_1(\mathcal{A}, T)$ implies König's lemma in `M`. -/
theorem satisfiesG1ChromaticNumber_implies_konig (hM : M.IsZFModel)
    (hc : SatisfiesG1ChromaticNumber M) : SatisfiesKonigRayChoice M := by
  refine (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr (by_contra fun hno ↦ ?_)
  obtain ⟨fam, hfamM, hfamFn, hne, hfin, hdisj, hnoPCF⟩ :=
    exists_disjoint_omega_family_not_hasPartialChoiceFunc hM hno
  obtain ⟨T, hTM, T_fn, hTFnM, hTBij, hdisjT⟩ :=
    exists_disjoint_seq_avoid hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))
  exact g1_not_hasChromaticNumber hM hfamM hTM hTFnM hfamFn hne hfin hdisj hnoPCF hTBij hdisjT
    (satisfiesG1ChromaticNumber_iff.mp hc (zfRange fam) fam T T_fn hfamM hTM hTFnM hfamFn
      (fun i hi A hiA ↦ ⟨hne i hi A hiA, hfin i hi A hiA⟩) hdisj hTBij hdisjT)

/-- Principle $\mathcal{C}_k$ (for any $k \ge 2$) implies König's lemma in `M`. -/
theorem satisfiesMinDegChromaticNumber_implies_konig (hM : M.IsZFModel) (hk : 2 ≤ k)
    (hc : SatisfiesMinDegChromaticNumber M k) : SatisfiesKonigRayChoice M := by
  refine (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr (by_contra fun hno ↦ ?_)
  obtain ⟨fam, hfamM, hfamFn, hne, hfd, hdisj, hnoPCF⟩ :=
    exists_disjoint_omega_k_mul_family_not_hasPartialChoiceFunc hM hk hno
  obtain ⟨T, hTM, T_fn, hTFnM, hTBij, hdisjT⟩ :=
    exists_disjoint_seq_avoid hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))
  have hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A :=
    fun i hi A hiA ↦ (hfd i hi A hiA).1
  have hdvd : ∀ A ∈ zfRange fam, k ∣ Nat.card ↥A := fun A hA ↦
    let ⟨i, hiA⟩ := mem_zfRange.mp hA
    (hfd i (ZFSet.pair_mem_prod.mp (hfamFn.1 hiA)).1 A hiA).2
  exact g1_not_hasChromaticNumber hM hfamM hTM hTFnM hfamFn hne hfin hdisj hnoPCF hTBij hdisjT
    (satisfiesMinDegChromaticNumber_iff.mp hc _ (g1Verts_mem hM hfamM hTM) _
      (g1Edges_mem hM hfamM hTFnM) (g1Graph_isZFGraph hTBij.isZFInjection hdisjT)
      (g1Graph_isZFInfinite hTBij.isZFInjection)
      (g1Graph_isZFLocallyFinite hfamFn hfin hdisj hTBij hdisjT)
      (g1Graph_isZFConnected hfamFn hTBij hdisjT)
      (g1Graph_minDegree_ge_of_dvd hfamFn hne hfin hdisj hTBij hdisjT hdvd))

/-- Existence of chromatic numbers for all infinite locally finite connected graphs implies
König's lemma in `M`. -/
theorem satisfiesILFCChromaticNumber_implies_konig (hM : M.IsZFModel)
    (hc : SatisfiesILFCChromaticNumber M) : SatisfiesKonigRayChoice M :=
  satisfiesG1ChromaticNumber_implies_konig hM <| satisfiesG1ChromaticNumber_iff.mpr
    fun _ fam T T_fn hfamM hTM hTFnM hfam hnf hdisj hT hdisjT ↦
      satisfiesILFCChromaticNumber_iff.mp hc (g1Verts fam T) (g1Verts_mem hM hfamM hTM)
        (g1Edges fam T_fn) (g1Edges_mem hM hfamM hTFnM)
        (g1Graph_isZFGraph hT.isZFInjection hdisjT)
        (g1Graph_isZFInfinite hT.isZFInjection)
        (g1Graph_isZFLocallyFinite hfam (fun i hi A hiA ↦ (hnf i hi A hiA).2) hdisj hT hdisjT)
        (g1Graph_isZFConnected hfam hT hdisjT)

/-- Existence of chromatic indices for all infinite locally finite connected graphs implies
König's lemma in `M`. -/
theorem satisfiesILFCChromaticIndex_implies_konig (hM : M.IsZFModel)
    (hc : SatisfiesILFCChromaticIndex M) : SatisfiesKonigRayChoice M := by
  refine (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr (by_contra fun hno ↦ ?_)
  obtain ⟨fam, hfamM, hfamFn, hne, hfin, hdisj, hnoPCF⟩ :=
    exists_disjoint_omega_family_not_hasPartialChoiceFunc hM hno
  obtain ⟨T, hTM, T_fn, hTFnM, hTBij, hdisjT⟩ :=
    exists_disjoint_seq_avoid hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))
  exact h1_not_hasChromaticIndex hM hfamM hTM hTFnM hfamFn hne hfin hdisj hnoPCF hTBij hdisjT
    (satisfiesILFCChromaticIndex_iff.mp hc _ (g1Verts_mem hM hfamM hTM) _
      (h1Edges_mem hM hfamM hTFnM) (h1Graph_isZFGraph hTBij.isZFInjection hdisjT)
      (g1Graph_isZFInfinite hTBij.isZFInjection)
      (h1Graph_isZFLocallyFinite hfamFn hfin hdisj hTBij hdisjT)
      (h1Graph_isZFConnected hfamFn hTBij hdisjT))

/-- König's lemma is equivalent to $\mathcal{C}$ in `M`. -/
theorem satisfiesKonigRayChoice_iff_satisfiesG1ChromaticNumber (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesG1ChromaticNumber M :=
  ⟨konig_implies_satisfiesG1ChromaticNumber hM, satisfiesG1ChromaticNumber_implies_konig hM⟩

/-- König's lemma is equivalent to $\mathcal{C}_k$ in `M` for any $k \ge 2$. -/
theorem satisfiesKonigRayChoice_iff_satisfiesMinDegChromaticNumber (hM : M.IsZFModel)
    (hk : 2 ≤ k) : SatisfiesKonigRayChoice M ↔ SatisfiesMinDegChromaticNumber M k :=
  ⟨konig_implies_satisfiesMinDegChromaticNumber hM k,
    satisfiesMinDegChromaticNumber_implies_konig hM hk⟩

/-- König's lemma is equivalent to every infinite locally finite connected graph having a
chromatic number in `M`. -/
theorem satisfiesKonigRayChoice_iff_satisfiesILFCChromaticNumber (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesILFCChromaticNumber M :=
  ⟨konig_implies_satisfiesILFCChromaticNumber hM, satisfiesILFCChromaticNumber_implies_konig hM⟩

/-- König's lemma is equivalent to every infinite locally finite connected graph having a
chromatic index in `M`. -/
theorem satisfiesKonigRayChoice_iff_satisfiesILFCChromaticIndex (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesILFCChromaticIndex M :=
  ⟨konig_implies_satisfiesILFCChromaticIndex hM, satisfiesILFCChromaticIndex_implies_konig hM⟩

attribute [nolint defsWithUnderscore]
  SatisfiesG1ChromaticNumber SatisfiesMinDegChromaticNumber SatisfiesILFCChromaticNumber
  SatisfiesILFCChromaticIndex SatisfiesILFCDistinguishingNumber SatisfiesILFCDistinguishingIndex

end Papers.arxiv_2309_06116
