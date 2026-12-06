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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2309_06116.CardinalAndFinite
public import Papers.arxiv_2309_06116.WellOrderedGraphs
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Section 6: Remarks on New Equivalents of the Axiom of Choice

Formalization of Section 6 (Remarks 6.1, 6.2, 6.3, Theorem 6.4, Remark 6.5, and the $K_1$
erratum and sharp `Nontrivial ↥V` repairs for minimal edge covers) of Amitayu Banerjee, Zalán
Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and covering
properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved inside an arbitrary
transitive $\mathsf{ZF}$ model under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {V E x : ZFSet.{u}}

/-! ### 1. Choice-Equivalent Graph Covering and Matching Principles in `M` -/

/-- Every connected graph in `M` has a minimal dominating set in `M`. -/
def SatisfiesConnectedMinimalDominatingSet (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → HasMinimalDominatingSet M V E
theorem satisfiesConnectedMinimalDominatingSet_def (M) :
    SatisfiesConnectedMinimalDominatingSet M =
      (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → HasMinimalDominatingSet M V E) :=
  by rfl
@[grind =] theorem satisfiesConnectedMinimalDominatingSet_iff :
    SatisfiesConnectedMinimalDominatingSet M ↔
      ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → HasMinimalDominatingSet M V E :=
  by rfl

/-- Every connected bipartite graph in `M` has a maximal matching in `M`. -/
def SatisfiesConnectedBipartiteMaximalMatching (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → IsZFBipartite M V E →
    HasMaximalMatching M V E
theorem satisfiesConnectedBipartiteMaximalMatching_def (M) :
    SatisfiesConnectedBipartiteMaximalMatching M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFBipartite M V E → HasMaximalMatching M V E) := by rfl
@[grind =] theorem satisfiesConnectedBipartiteMaximalMatching_iff :
    SatisfiesConnectedBipartiteMaximalMatching M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFBipartite M V E → HasMaximalMatching M V E := by rfl

/-- Every connected bipartite graph in `M` has a minimal edge cover in `M`. -/
def SatisfiesConnectedBipartiteMinimalEdgeCover (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → IsZFBipartite M V E →
    HasMinimalEdgeCover M V E
theorem satisfiesConnectedBipartiteMinimalEdgeCover_def (M) :
    SatisfiesConnectedBipartiteMinimalEdgeCover M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFBipartite M V E → HasMinimalEdgeCover M V E) := by rfl
@[grind =] theorem satisfiesConnectedBipartiteMinimalEdgeCover_iff :
    SatisfiesConnectedBipartiteMinimalEdgeCover M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFBipartite M V E → HasMinimalEdgeCover M V E := by rfl

/-- Every connected bipartite graph in `M` on at least two vertices has a minimal edge cover. -/
def SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → Nontrivial ↥V → IsZFConnected V E → IsZFBipartite M V E →
    HasMinimalEdgeCover M V E
theorem satisfiesNontrivialConnectedBipartiteMinimalEdgeCover_def (M) :
    SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      Nontrivial ↥V → IsZFConnected V E → IsZFBipartite M V E → HasMinimalEdgeCover M V E) :=
  by rfl
@[grind =] theorem satisfiesNontrivialConnectedBipartiteMinimalEdgeCover_iff :
    SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      Nontrivial ↥V → IsZFConnected V E → IsZFBipartite M V E → HasMinimalEdgeCover M V E :=
  by rfl

/-- Every connected rayless graph in `M` has a minimal dominating set in `M`. -/
def SatisfiesRaylessMinimalDominatingSet (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → IsZFRayless M V E →
    HasMinimalDominatingSet M V E
theorem satisfiesRaylessMinimalDominatingSet_def (M) :
    SatisfiesRaylessMinimalDominatingSet M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMinimalDominatingSet M V E) := by rfl
@[grind =] theorem satisfiesRaylessMinimalDominatingSet_iff :
    SatisfiesRaylessMinimalDominatingSet M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMinimalDominatingSet M V E := by rfl

/-- Every connected rayless graph in `M` has a maximal matching in `M`. -/
def SatisfiesRaylessMaximalMatching (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → IsZFRayless M V E →
    HasMaximalMatching M V E
theorem satisfiesRaylessMaximalMatching_def (M) :
    SatisfiesRaylessMaximalMatching M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMaximalMatching M V E) := by rfl
@[grind =] theorem satisfiesRaylessMaximalMatching_iff :
    SatisfiesRaylessMaximalMatching M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMaximalMatching M V E := by rfl

/-- Every connected rayless graph in `M` has a minimal edge cover in `M`. -/
def SatisfiesRaylessMinimalEdgeCover (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFConnected V E → IsZFRayless M V E →
    HasMinimalEdgeCover M V E
theorem satisfiesRaylessMinimalEdgeCover_def (M) :
    SatisfiesRaylessMinimalEdgeCover M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMinimalEdgeCover M V E) := by rfl
@[grind =] theorem satisfiesRaylessMinimalEdgeCover_iff :
    SatisfiesRaylessMinimalEdgeCover M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      IsZFConnected V E → IsZFRayless M V E → HasMinimalEdgeCover M V E := by rfl

/-- Every connected rayless graph in `M` on at least two vertices has a minimal edge cover. -/
def SatisfiesNontrivialRaylessMinimalEdgeCover (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → Nontrivial ↥V → IsZFConnected V E → IsZFRayless M V E →
    HasMinimalEdgeCover M V E
theorem satisfiesNontrivialRaylessMinimalEdgeCover_def (M) :
    SatisfiesNontrivialRaylessMinimalEdgeCover M = (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      Nontrivial ↥V → IsZFConnected V E → IsZFRayless M V E → HasMinimalEdgeCover M V E) := by rfl
@[grind =] theorem satisfiesNontrivialRaylessMinimalEdgeCover_iff :
    SatisfiesNontrivialRaylessMinimalEdgeCover M ↔ ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E →
      Nontrivial ↥V → IsZFConnected V E → IsZFRayless M V E → HasMinimalEdgeCover M V E := by rfl

/-! ### 2. Internal Definability, Choice Extraction, and $K_1$ Counterexample -/

private lemma upair_comm_ac (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]

private lemma mem_sym2_val {V : ZFSet.{u}} {a b w : ↥V} (h : w ∈ s(a, b)) :
    w.1 ∈ ({a.1, b.1} : ZFSet.{u}) :=
  (Sym2.mem_iff.mp h).elim
    (fun h' ↦ by rw [congrArg Subtype.val h']; exact ZFSet.mem_insert _ _)
    (fun h' ↦ by
      rw [congrArg Subtype.val h']; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private lemma upair_eq_iff_ac {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm_ac _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp

private lemma vecCons_succ_ac {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsDT (M : ZFClass.{u}) (k : ℕ) (t : (Fin k → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (k + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma dtVar {k : ℕ} (i : Fin k) : IsDT M k (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma dtConst {k : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) : IsDT M k (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsDT.lift {k : ℕ} {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) :
    IsDT M (k + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin k ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsDT.eq {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs = t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and ht₂.2)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ac]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsDT.mem {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ_ac]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsDT.pair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ac]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.upair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ac]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.ball (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((dtVar 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ac]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma IsDT.bex (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((dtVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ac]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma sep_mem_isDef (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private lemma sep_graph_mem_isDef (hM : M.IsZFModel) {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : ZFClass.IsDef M 2 (fun xs ↦ R (xs 1).1 (xs 0).1)) :
    (A.prod B).sep (fun p ↦ ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b ∧ R a b) ∈ M :=
  sep_mem_isDef hM (hM.isRudimentaryClosed.prod_mem hAM hBM) <|
    (dtConst hAM).bex hM.isTransitiveClass <| (dtConst hBM).bex hM.isTransitiveClass <|
      ((dtVar 2).eq ((dtVar 1).pair hM (dtVar 0))).and ((hR.relabel ![0, 1]).congr fun _ ↦ .rfl)

private lemma choice_of_existsUnique_def_rel (hM : M.IsZFModel) (hxM : x ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : ZFClass.IsDef M 2 (fun xs ↦ R (xs 1).1 (xs 0).1))
    (huniq : ∀ A ∈ x, ∃! y, y ∈ A ∧ R A y) : HasChoiceFunc M x := by
  let R' : ZFSet.{u} → ZFSet.{u} → Prop := fun A y ↦ y ∈ A ∧ R A y
  let c := (x.prod x.sUnion).sep (fun p ↦ ∃ A ∈ x, ∃ y ∈ x.sUnion, p = ZFSet.pair A y ∧ R' A y)
  have hcM : c ∈ M := sep_graph_mem_isDef hM hxM (hM.isRudimentaryClosed.sUnion_mem hxM)
    (((ZFClass.IsDef.of_mem 0 1).and hR).congr fun _ ↦ .rfl)
  have hiff : ∀ {A y}, A ∈ x → y ∈ x.sUnion → (ZFSet.pair A y ∈ c ↔ R' A y) :=
    fun {A y} hA hy ↦ ZFSet.mem_sep.trans ⟨fun ⟨_, _, _, _, _, hp, h⟩ ↦
        let ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; h,
      fun h ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hy⟩, A, hA, y, hy, rfl, h⟩⟩
  refine hasChoiceFunc_iff.mpr ⟨c, hcM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun A hA ↦ ?_⟩,
    fun A hA y hp ↦ ?_⟩
  · obtain ⟨y, hy, hyU⟩ := huniq A hA
    refine ⟨y, (hiff hA (ZFSet.mem_sUnion.mpr ⟨A, hA, hy.1⟩)).mpr hy, fun y' hy' ↦ ?_⟩
    obtain ⟨_, _, _, z, _, hp, hzR⟩ := ZFSet.mem_sep.mp hy'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact hyU _ hzR
  · obtain ⟨_, _, _, z, _, hpEq, hzR⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
    exact hzR.1

private lemma hasChoiceFunc_empty (hM : M.IsZFModel) : HasChoiceFunc M (∅ : ZFSet.{u}) :=
  hasChoiceFunc_iff.mpr ⟨∅, hM.isRudimentaryClosed.empty_mem,
    ⟨fun _ hp ↦ (ZFSet.notMem_empty _ hp).elim, fun _ ha ↦ (ZFSet.notMem_empty _ ha).elim⟩,
    fun _ ha ↦ (ZFSet.notMem_empty _ ha).elim⟩

/-! ### 3. The One-Vertex Counterexample $K_1$ and Erratum for Minimal Edge Covers -/

/-- Vertex set `{∅}` of the one-vertex graph $K_1$ in `ZFSet`. -/
def k1Verts : ZFSet.{u} := {∅}
theorem k1Verts_def : k1Verts.{u} = {∅} := by rfl
@[simp, grind =] theorem mem_k1Verts {z : ZFSet.{u}} : z ∈ k1Verts.{u} ↔ z = ∅ := by
  simp [k1Verts_def]

/-- Empty edge set `∅` of the one-vertex graph $K_1$ in `ZFSet`. -/
def k1Edges : ZFSet.{u} := ∅
theorem k1Edges_def : k1Edges.{u} = ∅ := by rfl
@[simp, grind =] theorem mem_k1Edges {e : ZFSet.{u}} : e ∈ k1Edges.{u} ↔ False := by
  simp [k1Edges_def]

/-- The one-vertex graph $K_1$ in `M` is connected, bipartite, and rayless, yet admits no edge
cover and hence no minimal edge cover in `M`. -/
theorem k1_isZFConnected_isZFBipartite_isZFRayless_not_hasMinimalEdgeCover (hM : M.IsZFModel) :
    k1Verts.{u} ∈ M ∧ k1Edges.{u} ∈ M ∧ IsZFGraph k1Verts.{u} k1Edges.{u} ∧
      IsZFConnected k1Verts.{u} k1Edges.{u} ∧ IsZFBipartite M k1Verts.{u} k1Edges.{u} ∧
      IsZFRayless M k1Verts.{u} k1Edges.{u} ∧
      ¬ HasMinimalEdgeCover M k1Verts.{u} k1Edges.{u} := by
  let hrud := hM.isRudimentaryClosed
  have hVM : k1Verts.{u} ∈ M := hrud.singleton_mem hrud.empty_mem
  have hEM : k1Edges.{u} ∈ M := hrud.empty_mem
  have hG : IsZFGraph k1Verts.{u} k1Edges.{u} :=
    isZFGraph_iff.mpr fun _ he ↦ (mem_k1Edges.mp he).elim
  have hsub : Subsingleton ↥k1Verts.{u} :=
    ⟨fun x y ↦ Subtype.ext ((mem_k1Verts.mp x.2).trans (mem_k1Verts.mp y.2).symm)⟩
  have hconn : IsZFConnected k1Verts.{u} k1Edges.{u} := by
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun x y ↦ Subsingleton.elim x y ▸ .refl _, ⟨⟨∅, mem_k1Verts.mpr rfl⟩⟩⟩
  have hbip : IsZFBipartite M k1Verts.{u} k1Edges.{u} :=
    isZFBipartite_iff.mpr ⟨k1Verts.{u}, hVM, ∅, hEM, by ext; simp, by ext; simp,
      fun x _ y _ hne _ ↦ hne (Subsingleton.elim x y),
      fun _ hx ↦ (ZFSet.notMem_empty _ (mem_toVertexSubset.mp hx)).elim⟩
  have hray : IsZFRayless M k1Verts.{u} k1Edges.{u} :=
    isZFRayless_of_isRayless SimpleGraph.IsRayless.of_finite
  refine ⟨hVM, hEM, hG, hconn, hbip, hray, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := hasMinimalEdgeCover_iff.mp h
  obtain ⟨hcovC, _⟩ := isZFMinimalEdgeCover_iff.mp hC
  obtain ⟨_, _, hcov⟩ := isZFEdgeCover_iff.mp hcovC
  obtain ⟨s, hs, _⟩ := (isEdgeCover_iff _ _).mp hcov |>.2 ⟨∅, mem_k1Verts.mpr rfl⟩
  obtain ⟨x, y, hne, _⟩ := mem_toEdgeSym2Set.mp hs
  exact hne (Subsingleton.elim x y)

/-- Item (4) of Theorem 6.4 in the paper fails in every transitive $\mathsf{ZF}$ model `M`
because $K_1$ is connected and bipartite yet has no minimal edge cover. -/
theorem not_theorem_6_4_item_4 (hM : M.IsZFModel) :
    ¬ SatisfiesConnectedBipartiteMinimalEdgeCover M := fun h ↦ by
  obtain ⟨hVM, hEM, hG, hconn, hbip, _, hno⟩ :=
    k1_isZFConnected_isZFBipartite_isZFRayless_not_hasMinimalEdgeCover hM
  exact hno (h k1Verts.{u} hVM k1Edges.{u} hEM hG hconn hbip)

/-- The antecedent of Clause (3) of Remark 6.5 in the paper (`SatisfiesRaylessMinimalEdgeCover M`)
fails in every transitive $\mathsf{ZF}$ model `M` because $K_1$ is connected and rayless yet has no
minimal edge cover, rendering the literal unqualified implication vacuous. -/
theorem not_remark_6_5_three (hM : M.IsZFModel) :
    ¬ SatisfiesRaylessMinimalEdgeCover M := fun h ↦ by
  obtain ⟨hVM, hEM, hG, hconn, _, hray, hno⟩ :=
    k1_isZFConnected_isZFBipartite_isZFRayless_not_hasMinimalEdgeCover hM
  exact hno (h k1Verts.{u} hVM k1Edges.{u} hEM hG hconn hray)

/-! ### 4. Remark 6.1 and Remark 6.5(1): Graph $G_5$ and Minimal Dominating Sets -/

private def g5Base (x : ZFSet.{u}) : ZFSet.{u} := x.sUnion.prod {∅, {∅}}

private def g5Center (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (g5Base x) ∅

private def g5Verts (x : ZFSet.{u}) : ZFSet.{u} := insert (g5Center x) (g5Base x)

private def g5Edges (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ((g5Verts x).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ a ∈ x.sUnion, e = {ZFSet.pair a ∅, g5Center x}) ∨
    (∃ A ∈ x, ∃ a₁ ∈ A, ∃ m₁ ∈ ({∅, {∅}} : ZFSet.{u}), ∃ a₂ ∈ A,
      ∃ m₂ ∈ ({∅, {∅}} : ZFSet.{u}), ZFSet.pair a₁ m₁ ≠ ZFSet.pair a₂ m₂ ∧
        e = {ZFSet.pair a₁ m₁, ZFSet.pair a₂ m₂})

private lemma g5_props (hM : M.IsZFModel) (hxM : x ∈ M) :
    g5Verts x ∈ M ∧ g5Edges M x ∈ M ∧ IsZFGraph (g5Verts x) (g5Edges M x) ∧
      IsZFConnected (g5Verts x) (g5Edges M x) ∧
      ((∀ A ∈ x, Finite ↥A) → (∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) →
        IsZFRayless M (g5Verts x) (g5Edges M x)) ∧
      ((∅ : ZFSet.{u}) ∉ x → (∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) →
        HasMinimalDominatingSet M (g5Verts x) (g5Edges M x) → HasChoiceFunc M x) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have h01M : ({∅, {∅}} : ZFSet.{u}) ∈ M :=
    hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem)
  have hxUM : x.sUnion ∈ M := hrud.sUnion_mem hxM
  have hbaseM : g5Base x ∈ M := hrud.prod_mem hxUM h01M
  have hcentM : g5Center x ∈ M := hrud.pair_mem hbaseM hrud.empty_mem
  have hVM : g5Verts x ∈ M := hrud.insert_mem hcentM hbaseM
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hPM : (g5Verts x).powerset.sep (· ∈ M) ∈ M := hM.satisfiesPowerset _ hVM
  have hEM : g5Edges M x ∈ M := sep_mem_isDef hM hPM <|
    ((dtConst hxUM).bex htr <|
      (dtVar 1).eq (((dtVar 0).pair hM (dtConst h0M)).upair hM (dtConst hcentM))).or <|
    (dtConst hxM).bex htr <| (dtVar 0).bex htr <| (dtConst h01M).bex htr <|
    (dtVar 2).bex htr <| (dtConst h01M).bex htr <|
      (((dtVar 3).pair hM (dtVar 2)).eq ((dtVar 1).pair hM (dtVar 0))).not.and <|
      (dtVar 5).eq (((dtVar 3).pair hM (dtVar 2)).upair hM ((dtVar 1).pair hM (dtVar 0)))
  have ht_notMem : g5Center x ∉ g5Base x := pair_notMem_left (g5Base x) ∅
  have h0_ne_s0 : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦
    ZFSet.notMem_empty ∅ ((ZFSet.ext_iff.mp h ∅).mpr (ZFSet.mem_singleton.mpr rfl))
  have hpair_mem_V : ∀ {a m : ZFSet.{u}}, a ∈ x.sUnion → m ∈ ({∅, {∅}} : ZFSet.{u}) →
      ZFSet.pair a m ∈ g5Verts x := fun ha hm ↦
    ZFSet.mem_insert_of_mem _ (ZFSet.pair_mem_prod.mpr ⟨ha, hm⟩)
  have hupair_mem_P : ∀ {u v : ZFSet.{u}}, u ∈ g5Verts x → v ∈ g5Verts x →
      ({u, v} : ZFSet.{u}) ∈ (g5Verts x).powerset.sep (· ∈ M) := fun hu hv ↦
    ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
      hrud.upair_mem (htr.mem_of_mem hVM hu) (htr.mem_of_mem hVM hv)⟩
  have hmem_E1 : ∀ {a : ZFSet.{u}}, a ∈ x.sUnion →
      ({ZFSet.pair a ∅, g5Center x} : ZFSet.{u}) ∈ g5Edges M x := fun {a} ha ↦
    ZFSet.mem_sep.mpr ⟨hupair_mem_P (hpair_mem_V ha (ZFSet.mem_insert _ _))
        (ZFSet.mem_insert _ _), Or.inl ⟨a, ha, rfl⟩⟩
  have hmem_E2 : ∀ {A a₁ m₁ a₂ m₂ : ZFSet.{u}}, A ∈ x → a₁ ∈ A → m₁ ∈ ({∅, {∅}} : ZFSet.{u}) →
      a₂ ∈ A → m₂ ∈ ({∅, {∅}} : ZFSet.{u}) → ZFSet.pair a₁ m₁ ≠ ZFSet.pair a₂ m₂ →
      ({ZFSet.pair a₁ m₁, ZFSet.pair a₂ m₂} : ZFSet.{u}) ∈ g5Edges M x :=
    fun {A a₁ m₁ a₂ m₂} hA ha₁ hm₁ ha₂ hm₂ hne ↦ ZFSet.mem_sep.mpr
      ⟨hupair_mem_P (hpair_mem_V (ZFSet.mem_sUnion.mpr ⟨A, hA, ha₁⟩) hm₁)
          (hpair_mem_V (ZFSet.mem_sUnion.mpr ⟨A, hA, ha₂⟩) hm₂),
        Or.inr ⟨A, hA, a₁, ha₁, m₁, hm₁, a₂, ha₂, m₂, hm₂, hne, rfl⟩⟩
  have hG : IsZFGraph (g5Verts x) (g5Edges M x) := isZFGraph_iff.mpr fun e he ↦ by
    obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp he
    rcases hcond with ⟨a, ha, rfl⟩ | ⟨A, hA, a₁, ha₁, m₁, hm₁, a₂, ha₂, m₂, hm₂, hne, rfl⟩
    · refine ⟨ZFSet.pair a ∅, hpair_mem_V ha (ZFSet.mem_insert _ _), g5Center x,
        ZFSet.mem_insert _ _, fun h ↦ ht_notMem (h ▸ ZFSet.pair_mem_prod.mpr
          ⟨ha, ZFSet.mem_insert _ _⟩), rfl⟩
    · exact ⟨ZFSet.pair a₁ m₁, hpair_mem_V (ZFSet.mem_sUnion.mpr ⟨A, hA, ha₁⟩) hm₁,
        ZFSet.pair a₂ m₂, hpair_mem_V (ZFSet.mem_sUnion.mpr ⟨A, hA, ha₂⟩) hm₂, hne, rfl⟩
  have hconn : IsZFConnected (g5Verts x) (g5Edges M x) := by
    let tV : ↥(g5Verts x) := ⟨g5Center x, ZFSet.mem_insert _ _⟩
    have hreach : ∀ v : ↥(g5Verts x), (zfSimpleGraph (g5Verts x) (g5Edges M x)).Reachable v tV :=
      fun v ↦ by
        rcases ZFSet.mem_insert_iff.mp v.2 with hv | hv
        · exact (Subtype.ext hv : v = tV) ▸ .refl _
        · obtain ⟨a, haU, m, hm, hvm⟩ := ZFSet.mem_prod.mp hv
          let v₀ : ↥(g5Verts x) := ⟨ZFSet.pair a ∅, hpair_mem_V haU (ZFSet.mem_insert _ _)⟩
          have hadj0 : (zfSimpleGraph (g5Verts x) (g5Edges M x)).Adj v₀ tV :=
            zfSimpleGraph_adj.mpr ⟨fun h ↦ ht_notMem
              ((show ZFSet.pair a ∅ = g5Center x from congrArg Subtype.val h) ▸
                ZFSet.pair_mem_prod.mpr ⟨haU, ZFSet.mem_insert _ _⟩), hmem_E1 haU⟩
          rcases ZFSet.mem_insert_iff.mp hm with rfl | hm'
          · exact (Subtype.ext hvm : v = v₀) ▸ hadj0.reachable
          · obtain rfl := ZFSet.mem_singleton.mp hm'
            obtain ⟨A, hAx, haA⟩ := ZFSet.mem_sUnion.mp haU
            have hne : ZFSet.pair a {∅} ≠ ZFSet.pair a ∅ := fun h ↦
              h0_ne_s0 (ZFSet.pair_injective h).2.symm
            have hadj1 : (zfSimpleGraph (g5Verts x) (g5Edges M x)).Adj v v₀ :=
              zfSimpleGraph_adj.mpr ⟨fun h ↦ hne (hvm.symm.trans (congrArg Subtype.val h)),
                hvm.symm ▸ hmem_E2 hAx haA
                  (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
                  haA (ZFSet.mem_insert _ _) hne⟩
            exact hadj1.reachable.trans hadj0.reachable
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨tV⟩⟩
  have hmem_other : ∀ {A : ZFSet.{u}} {u v : ZFSet.{u}},
      A ∈ x → (∀ B ∈ x, ∀ C ∈ x, B ≠ C → B ∩ C = ∅) →
      u ∈ A.prod {∅, {∅}} → v ≠ g5Center x → ({u, v} : ZFSet.{u}) ∈ g5Edges M x →
      v ∈ A.prod {∅, {∅}} := by
    intro A u v hAx hdisj huA hvnt huvE
    obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp huvE
    rcases hcond with ⟨a, _, hp⟩ | ⟨A', hA', a₁, ha₁, m₁, hm₁, a₂, ha₂, m₂, hm₂, _, hp⟩
    · rcases upair_eq_iff_ac.mp hp with ⟨rfl, hvt⟩ | ⟨hvt, rfl⟩
      · exact (hvnt hvt).elim
      · obtain ⟨b, hbA, m, hm, hbu⟩ := ZFSet.mem_prod.mp huA
        exact (ht_notMem (hvt.symm ▸ hbu ▸ ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_sUnion.mpr ⟨A, hAx, hbA⟩, hm⟩)).elim
    · have hmemA' : ∀ {w : ZFSet.{u}}, w ∈ ({u, v} : ZFSet.{u}) → w ∈ A'.prod {∅, {∅}} := by
        intro w hw; rw [hp] at hw
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hw'
        · exact ZFSet.pair_mem_prod.mpr ⟨ha₁, hm₁⟩
        · exact ZFSet.mem_singleton.mp hw' ▸ ZFSet.pair_mem_prod.mpr ⟨ha₂, hm₂⟩
      obtain ⟨b₁, hb₁, _, _, hbu⟩ := ZFSet.mem_prod.mp huA
      obtain ⟨b₂, hb₂, _, _, hbv⟩ := ZFSet.mem_prod.mp (hmemA' (ZFSet.mem_insert _ _))
      have hAA' : A = A' := by
        by_contra hne
        have heq := (ZFSet.pair_injective (hbu.symm.trans hbv)).1
        exact ZFSet.notMem_empty b₁
          (hdisj A hAx A' hA' hne ▸ ZFSet.mem_inter.mpr ⟨hb₁, heq ▸ hb₂⟩)
      exact hAA' ▸ hmemA' (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
  refine ⟨hVM, hEM, hG, hconn, fun hfin hdisj ↦ isZFRayless_iff.mpr fun hray ↦ ?_,
      fun h0x hdisj hMD ↦ ?_⟩
  · obtain ⟨r, hr, _⟩ := hasZFRay_iff.mp hray
    rw [SimpleGraph.isRay_iff] at hr
    have hk : ∃ k₀ : ℕ, ∀ n ≥ k₀, (r n).1 ≠ g5Center x := by
      by_cases hex : ∃ k, (r k).1 = g5Center x
      · obtain ⟨k, hk⟩ := hex
        exact ⟨k + 1, fun n hn heq ↦ by have := hr.1 (Subtype.ext (heq.trans hk.symm)); omega⟩
      · exact ⟨0, fun n _ heq ↦ hex ⟨n, heq⟩⟩
    obtain ⟨k₀, hk₀⟩ := hk
    have hrk₀ : (r k₀).1 ∈ g5Base x :=
      (ZFSet.mem_insert_iff.mp (r k₀).2).resolve_left (hk₀ k₀ le_rfl)
    obtain ⟨a₀, ha₀U, m₀, hm₀, hrEq⟩ := ZFSet.mem_prod.mp hrk₀
    obtain ⟨A₀, hA₀x, ha₀A₀⟩ := ZFSet.mem_sUnion.mp ha₀U
    have hstay : ∀ n : ℕ, (r (k₀ + n)).1 ∈ A₀.prod {∅, {∅}} := by
      intro n; induction n with
      | zero => exact (show (r (k₀ + 0)).1 = ZFSet.pair a₀ m₀ from hrEq).symm ▸
          ZFSet.pair_mem_prod.mpr ⟨ha₀A₀, hm₀⟩
      | succ n ih =>
        exact hmem_other hA₀x hdisj ih (hk₀ (k₀ + n + 1) (by omega))
          (zfSimpleGraph_adj.mp (hr.2 (k₀ + n))).2
    have _ : Finite ↥A₀ := hfin A₀ hA₀x
    have _ : Finite ↥(A₀.prod ({∅, {∅}} : ZFSet.{u})) := by
      refine Finite.of_surjective (fun p : ↥A₀ × Bool ↦
          (⟨ZFSet.pair p.1.1 (if p.2 then ∅ else {∅}), ZFSet.pair_mem_prod.mpr
            ⟨p.1.2, by by_cases hb : p.2 <;> simp [hb]⟩⟩ : ↥(A₀.prod ({∅, {∅}} : ZFSet.{u}))))
        fun ⟨z, hz⟩ ↦ ?_
      obtain ⟨a, ha, m, hm, rfl⟩ := ZFSet.mem_prod.mp hz
      rcases ZFSet.mem_insert_iff.mp hm with rfl | hm'
      · exact ⟨(⟨a, ha⟩, true), by simp⟩
      · exact ZFSet.mem_singleton.mp hm' ▸ ⟨(⟨a, ha⟩, false), by simp⟩
    have _ : Infinite ↥(A₀.prod ({∅, {∅}} : ZFSet.{u})) :=
      Infinite.of_injective (fun n : ℕ ↦ (⟨(r (k₀ + n)).1, hstay n⟩ :
        ↥(A₀.prod ({∅, {∅}} : ZFSet.{u})))) fun m n hmn ↦ by
          have := hr.1 (Subtype.ext
            (congrArg (fun z : ↥(A₀.prod ({∅, {∅}} : ZFSet.{u})) ↦ z.1) hmn))
          omega
    exact not_finite ↥(A₀.prod ({∅, {∅}} : ZFSet.{u}))
  · obtain ⟨D, hD⟩ := hasMinimalDominatingSet_iff.mp hMD
    obtain ⟨hDomD, hmin⟩ := isZFMinimalDominatingSet_iff.mp hD
    obtain ⟨hDM, hDV, hdom⟩ := isZFDominatingSet_iff.mp hDomD
    have hhit : ∀ A ∈ x, ∃ u ∈ A.prod ({∅, {∅}} : ZFSet.{u}), u ∈ D := fun A hAx ↦ by
      obtain ⟨a, haA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left fun h ↦ h0x (h ▸ hAx)
      let y : ↥(g5Verts x) := ⟨ZFSet.pair a {∅}, hpair_mem_V (ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩)
        (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩
      by_cases hyD : y.1 ∈ D
      · exact ⟨y.1, ZFSet.pair_mem_prod.mpr
          ⟨haA, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩, hyD⟩
      · obtain ⟨z, hzD, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom y fun hy ↦
          hyD (mem_toVertexSubset.mp hy)
        have hznt : z.1 ≠ g5Center x := fun hzt ↦ by
          obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp hadj).2
          rcases hcond with ⟨a', _, hp⟩ | ⟨A', hA', a₁, ha₁, m₁, hm₁, a₂, ha₂, m₂, hm₂, _, hp⟩
          · rcases upair_eq_iff_ac.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h0_ne_s0 (ZFSet.pair_injective h1).2.symm
            · exact ht_notMem (h1.symm ▸ ZFSet.pair_mem_prod.mpr
                ⟨ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩,
                  ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩)
          · have hm : g5Center x ∈ ({ZFSet.pair a₁ m₁, ZFSet.pair a₂ m₂} : ZFSet.{u}) :=
              hp ▸ hzt ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
            rcases ZFSet.mem_insert_iff.mp hm with h1 | h2
            · exact ht_notMem (h1 ▸ ZFSet.pair_mem_prod.mpr
                ⟨ZFSet.mem_sUnion.mpr ⟨A', hA', ha₁⟩, hm₁⟩)
            · exact ht_notMem ((ZFSet.mem_singleton.mp h2) ▸ ZFSet.pair_mem_prod.mpr
                ⟨ZFSet.mem_sUnion.mpr ⟨A', hA', ha₂⟩, hm₂⟩)
        exact ⟨z.1, hmem_other hAx hdisj (ZFSet.pair_mem_prod.mpr
          ⟨haA, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩) hznt
          (zfSimpleGraph_adj.mp hadj).2, mem_toVertexSubset.mp hzD⟩
    have huniq : ∀ A ∈ x, ∀ u ∈ A.prod ({∅, {∅}} : ZFSet.{u}),
        ∀ v ∈ A.prod ({∅, {∅}} : ZFSet.{u}), u ∈ D → v ∈ D → u = v := by
      intro A hAx u huA v hvA huD hvD; by_contra hne
      classical
      let isZ (w : ZFSet.{u}) : Prop := ∃ a ∈ A, w = ZFSet.pair a ∅
      let keep := if isZ u then u else v
      let drop := if isZ u then v else u
      have hkd : keep ≠ drop := by by_cases h : isZ u <;> simp [keep, drop, h, hne, Ne.symm hne]
      have hkA : keep ∈ A.prod {∅, {∅}} := by by_cases h : isZ u <;> simp [keep, h, huA, hvA]
      have hdA : drop ∈ A.prod {∅, {∅}} := by by_cases h : isZ u <;> simp [drop, h, huA, hvA]
      have hkD : keep ∈ D := by by_cases h : isZ u <;> simp [keep, h, huD, hvD]
      have hdD : drop ∈ D := by by_cases h : isZ u <;> simp [drop, h, huD, hvD]
      have hk_of_d : isZ drop → isZ keep := by
        by_cases h : isZ u <;> simp [keep, drop, h]
      have hedg_mem : ∀ {p q : ZFSet.{u}}, p ∈ A.prod {∅, {∅}} → q ∈ A.prod {∅, {∅}} →
          p ≠ q → ({p, q} : ZFSet.{u}) ∈ g5Edges M x := fun hp hq hpq ↦ by
        obtain ⟨a₁, ha₁, m₁, hm₁, rfl⟩ := ZFSet.mem_prod.mp hp
        obtain ⟨a₂, ha₂, m₂, hm₂, rfl⟩ := ZFSet.mem_prod.mp hq
        exact hmem_E2 hAx ha₁ hm₁ ha₂ hm₂ hpq
      have hD'M : D \ {drop} ∈ M :=
        hrud.sdiff_mem hDM (hrud.singleton_mem (htr.mem_of_mem hDM hdD))
      have hD'V : D \ {drop} ⊆ g5Verts x := fun z hz ↦ hDV (ZFSet.mem_sdiff.mp hz).1
      have hD'dom : (zfSimpleGraph (g5Verts x) (g5Edges M x)).IsDominatingSet
          (toVertexSubset (g5Verts x) (D \ {drop})) := by
        rw [SimpleGraph.isDominatingSet_iff]; intro w hw
        have hkD' : (⟨keep, hDV hkD⟩ : ↥(g5Verts x)) ∈
            toVertexSubset (g5Verts x) (D \ {drop}) :=
          mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr
            ⟨hkD, fun h ↦ hkd (ZFSet.mem_singleton.mp h)⟩)
        by_cases hwd : w.1 = drop
        · exact ⟨⟨keep, hDV hkD⟩, hkD', zfSimpleGraph_adj.mpr
            ⟨fun h ↦ hkd.symm (hwd ▸ congrArg Subtype.val h),
              hedg_mem (hwd ▸ hdA) hkA (hwd ▸ hkd.symm)⟩⟩
        · have hwD : w ∉ toVertexSubset (g5Verts x) D := fun h ↦
            hw (mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr
              ⟨mem_toVertexSubset.mp h, fun h' ↦ hwd (ZFSet.mem_singleton.mp h')⟩))
          obtain ⟨z, hzD, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom w hwD
          by_cases hzd : z.1 = drop
          · by_cases hwt : w.1 = g5Center x
            · have hdt : ({drop, g5Center x} : ZFSet.{u}) ∈ g5Edges M x := by
                rw [← hzd, ← hwt, upair_comm_ac]; exact (zfSimpleGraph_adj.mp hadj).2
              obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp hdt
              rcases hcond with ⟨a, _, hp⟩ |
                  ⟨A', hA', a₁, ha₁, m₁, hm₁, a₂, ha₂, m₂, hm₂, _, hp⟩
              · have hdZ : isZ drop := by
                  obtain ⟨a', ha'A, m', hm', hdEq⟩ := ZFSet.mem_prod.mp hdA
                  rcases upair_eq_iff_ac.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
                  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hdEq.symm.trans h1)
                    exact ⟨_, ha'A, hdEq⟩
                  · exact (ht_notMem (h1 ▸ hdEq ▸ ZFSet.pair_mem_prod.mpr
                      ⟨ZFSet.mem_sUnion.mpr ⟨A, hAx, ha'A⟩, hm'⟩)).elim
                obtain ⟨ak, hak, hkEq⟩ := hk_of_d hdZ
                exact ⟨⟨keep, hDV hkD⟩, hkD', zfSimpleGraph_adj.mpr
                  ⟨fun h ↦ ht_notMem ((show g5Center x = ZFSet.pair ak ∅ from
                      hwt.symm.trans ((congrArg Subtype.val h).trans hkEq)) ▸
                      ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sUnion.mpr ⟨A, hAx, hak⟩,
                        ZFSet.mem_insert _ _⟩),
                    by change ({w.1, keep} : ZFSet.{u}) ∈ g5Edges M x
                       rw [hwt, hkEq, upair_comm_ac]
                       exact hmem_E1 (ZFSet.mem_sUnion.mpr ⟨A, hAx, hak⟩)⟩⟩
              · have hm : g5Center x ∈ ({ZFSet.pair a₁ m₁, ZFSet.pair a₂ m₂} : ZFSet.{u}) :=
                  hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
                rcases ZFSet.mem_insert_iff.mp hm with h1 | h2
                · exact (ht_notMem (h1 ▸ ZFSet.pair_mem_prod.mpr
                    ⟨ZFSet.mem_sUnion.mpr ⟨A', hA', ha₁⟩, hm₁⟩)).elim
                · exact (ht_notMem ((ZFSet.mem_singleton.mp h2) ▸ ZFSet.pair_mem_prod.mpr
                    ⟨ZFSet.mem_sUnion.mpr ⟨A', hA', ha₂⟩, hm₂⟩)).elim
            · have hwA : w.1 ∈ A.prod {∅, {∅}} := hmem_other hAx hdisj (hzd ▸ hdA) hwt
                (upair_comm_ac _ _ ▸ (zfSimpleGraph_adj.mp hadj).2)
              have hwk : w.1 ≠ keep := fun h ↦ hwD (mem_toVertexSubset.mpr (h ▸ hkD))
              exact ⟨⟨keep, hDV hkD⟩, hkD', zfSimpleGraph_adj.mpr
                ⟨fun h ↦ hwk (congrArg Subtype.val h), hedg_mem hwA hkA hwk⟩⟩
          · exact ⟨z, mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr
              ⟨mem_toVertexSubset.mp hzD, fun h ↦ hzd (ZFSet.mem_singleton.mp h)⟩), hadj⟩
      have heq := hmin (D \ {drop})
        (isZFDominatingSet_iff.mpr ⟨hD'M, hD'V, hD'dom⟩) fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1
      exact (ZFSet.mem_sdiff.mp (heq.symm ▸ hdD)).2 (ZFSet.mem_singleton.mpr rfl)
    refine choice_of_existsUnique_def_rel hM hxM (R := fun _ y ↦
        ∃ m ∈ ({∅, {∅}} : ZFSet.{u}), ZFSet.pair y m ∈ D)
      ((dtConst h01M).bex htr (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hDM))) fun A hAx ↦ ?_
    obtain ⟨u, huA, huD⟩ := hhit A hAx
    obtain ⟨y, hyA, m, hm, rfl⟩ := ZFSet.mem_prod.mp huA
    refine ⟨y, ⟨hyA, m, hm, huD⟩, fun y' ⟨hy'A, m', hm', hy'D⟩ ↦ ?_⟩
    exact (ZFSet.pair_injective (huniq A hAx _ (ZFSet.pair_mem_prod.mpr ⟨hy'A, hm'⟩) _
      (ZFSet.pair_mem_prod.mpr ⟨hyA, hm⟩) hy'D huD)).1

/-- **Remark 6.1**: If every connected graph in `M` has a minimal dominating set in `M`, then `M`
satisfies the Axiom of Choice. -/
theorem remark_6_1 (hM : M.IsZFModel) (h : SatisfiesConnectedMinimalDominatingSet M) :
    M.SatisfiesChoice := by
  rw [satisfiesChoice_iff_forall_disjoint_set hM]; intro x hxM h0x hdisj
  obtain ⟨hVM, hEM, hG, hconn, _, hchoice⟩ := g5_props hM hxM
  exact hchoice h0x hdisj (h (g5Verts x) hVM (g5Edges M x) hEM hG hconn)

/-- **Remark 6.5 (1)**: If every connected rayless graph in `M` has a minimal dominating set in
`M`, then `M` satisfies $\mathsf{AC}_{\mathrm{fin}}$. -/
theorem remark_6_5_one (hM : M.IsZFModel) (h : SatisfiesRaylessMinimalDominatingSet M) :
    SatisfiesACFin M := by
  rw [satisfiesACFin_iff_forall_disjoint_set hM]; intro x hxM h0x hfin hdisj
  obtain ⟨hVM, hEM, hG, hconn, hray, hchoice⟩ := g5_props hM hxM
  exact hchoice h0x hdisj (h (g5Verts x) hVM (g5Edges M x) hEM hG hconn (hray hfin hdisj))

/-! ### 5. Remark 6.2 and Remark 6.5(3): Graph $G_6$ and Minimal Edge Covers -/

private lemma not_both_other_incident_of_mem_minimalEdgeCover (hM : M.IsZFModel)
    (hG : IsZFGraph V E) {C : ZFSet.{u}} (hC : IsZFMinimalEdgeCover M V E C) {u v : ZFSet.{u}}
    (huv : ({u, v} : ZFSet.{u}) ∈ C) :
    ¬ ((∃ e₁ ∈ C, e₁ ≠ {u, v} ∧ u ∈ e₁) ∧ (∃ e₂ ∈ C, e₂ ≠ {u, v} ∧ v ∈ e₂)) := by
  rintro ⟨⟨e₁, he₁C, he₁ne, hue₁⟩, ⟨e₂, he₂C, he₂ne, hve₂⟩⟩
  obtain ⟨hecC, hmin⟩ := isZFMinimalEdgeCover_iff.mp hC
  obtain ⟨hCM, hCE, hcov⟩ := isZFEdgeCover_iff.mp hecC
  let hrud := hM.isRudimentaryClosed; let htr := hM.isTransitiveClass
  let C' := C \ {({u, v} : ZFSet.{u})}
  have hC'M : C' ∈ M := hrud.sdiff_mem hCM (hrud.singleton_mem (htr.mem_of_mem hCM huv))
  have hC'E : C' ⊆ E := fun _ hz ↦ hCE (ZFSet.mem_sdiff.mp hz).1
  have hmemC' : ∀ {e : ZFSet.{u}}, e ∈ C → e ≠ {u, v} → e ∈ C' := fun he hne ↦
    ZFSet.mem_sdiff.mpr ⟨he, fun h ↦ hne (ZFSet.mem_singleton.mp h)⟩
  have hincC' : ∀ {e : ZFSet.{u}} {w : ↥V}, e ∈ C' → w.1 ∈ e →
      ∃ s ∈ toEdgeSym2Set V C', w ∈ s := fun {e w} he hw ↦ by
    obtain ⟨a, ha, b, hb, hne, rfl⟩ := isZFGraph_iff.mp hG e (hC'E he)
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mk_mem_toEdgeSym2Set_iff.mpr
      ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩,
      (ZFSet.mem_insert_iff.mp hw).elim
        (fun h ↦ Sym2.mem_iff.mpr (Or.inl (Subtype.ext h)))
        (fun h ↦ Sym2.mem_iff.mpr (Or.inr (Subtype.ext (ZFSet.mem_singleton.mp h))))⟩
  have hC'cov : IsEdgeCover (zfSimpleGraph V E) (toEdgeSym2Set V C') := by
    rw [isEdgeCover_iff]
    refine ⟨fun s hs ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨a, b, hne, rfl, hab⟩ := mem_toEdgeSym2Set.mp hs
      exact zfSimpleGraph_adj.mpr ⟨hne, hC'E hab⟩
    · obtain ⟨s, hsC, hws⟩ := (isEdgeCover_iff _ _).mp hcov |>.2 w
      obtain ⟨a, b, _, rfl, habC⟩ := mem_toEdgeSym2Set.mp hsC
      have hwab : w.1 ∈ ({a.1, b.1} : ZFSet.{u}) := mem_sym2_val hws
      by_cases heq : ({a.1, b.1} : ZFSet.{u}) = {u, v}
      · have hwuv : w.1 = u ∨ w.1 = v := by
          rcases ZFSet.mem_insert_iff.mp (heq ▸ hwab) with h | h
          · exact Or.inl h
          · exact Or.inr (ZFSet.mem_singleton.mp h)
        exact hwuv.elim (fun h ↦ hincC' (hmemC' he₁C he₁ne) (h ▸ hue₁))
          (fun h ↦ hincC' (hmemC' he₂C he₂ne) (h ▸ hve₂))
      · exact hincC' (hmemC' habC heq) hwab
  have heq := hmin C' (isZFEdgeCover_iff.mpr ⟨hC'M, hC'E, hC'cov⟩)
    fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1
  exact (ZFSet.mem_sdiff.mp (heq.symm ▸ huv)).2 (ZFSet.mem_singleton.mpr rfl)

private def idFam (x : ZFSet.{u}) : ZFSet.{u} :=
  (x.prod x).sep fun p ↦ ∃ A ∈ x, p = ZFSet.pair A A

private lemma idFam_props (hM : M.IsZFModel) (hxM : x ∈ M) :
    idFam x ∈ M ∧ ZFSet.IsFunc x x (idFam x) ∧ zfRange (idFam x) = x ∧
      (∀ A ∈ x, ZFSet.pair A A ∈ idFam x) ∧
      (∀ A B, ZFSet.pair A B ∈ idFam x → A ∈ x ∧ B = A) := by
  let hrud := hM.isRudimentaryClosed; let htr := hM.isTransitiveClass
  have hidM : idFam x ∈ M := sep_mem_isDef hM (hrud.prod_mem hxM hxM) <|
    (dtConst hxM).bex htr <| (dtVar 1).eq ((dtVar 0).pair hM (dtVar 0))
  have hidMem : ∀ {A B}, ZFSet.pair A B ∈ idFam x → A ∈ x ∧ B = A := fun h ↦ by
    obtain ⟨_, A', hA', hp⟩ := ZFSet.mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact ⟨hA', rfl⟩
  have hidPair : ∀ A ∈ x, ZFSet.pair A A ∈ idFam x := fun A hA ↦
    ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hA⟩, A, hA, rfl⟩
  have hidRange : zfRange (idFam x) = x := ZFSet.ext fun A ↦ mem_zfRange.trans
    ⟨fun ⟨_, h⟩ ↦ (hidMem h).2 ▸ (hidMem h).1, fun hA ↦ ⟨A, hidPair A hA⟩⟩
  exact ⟨hidM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun A hA ↦
      ⟨A, hidPair A hA, fun B hB ↦ (hidMem hB).2⟩⟩, hidRange, hidPair, fun _ _ ↦ hidMem⟩

private def g6Center (x B_tot : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (B_tot ∪ x.sUnion) ∅

private def g6Verts (x B_tot : ZFSet.{u}) : ZFSet.{u} :=
  insert (g6Center x B_tot) (B_tot ∪ x.sUnion)

private def g6Edges (M : ZFClass.{u}) (x famB B_tot : ZFSet.{u}) : ZFSet.{u} :=
  ((g6Verts x B_tot).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ a ∈ x.sUnion, e = {a, g6Center x B_tot}) ∨
    (∃ A ∈ x, ∃ B ∈ zfRange famB, ZFSet.pair A B ∈ famB ∧ ∃ a ∈ A, ∃ b ∈ B, e = {a, b})

private lemma g6_of_families (hM : M.IsZFModel) (hxM : x ∈ M) {famB famR : ZFSet.{u}}
    (hfamBM : famB ∈ M) (hfamRM : famR ∈ M)
    (hfB : ZFSet.IsFunc x (zfRange famB) famB) (hfR : ZFSet.IsFunc x (zfRange famR) famR)
    (hdisjB : (zfRange famB).sUnion ∩ x.sUnion = ∅)
    (hpdisjB : ∀ A₁ ∈ x, ∀ A₂ ∈ x, A₁ ≠ A₂ → ∀ B₁ B₂,
      ZFSet.pair A₁ B₁ ∈ famB → ZFSet.pair A₂ B₂ ∈ famB → B₁ ∩ B₂ = ∅)
    (hfib : ∀ A ∈ x, ∀ B R, ZFSet.pair A B ∈ famB → ZFSet.pair A R ∈ famR →
      B ≠ ∅ ∧ R ⊆ B.prod B ∧ IsWellOrder ↥B (fun u v ↦ ZFSet.pair u.1 v.1 ∈ R) ∧
      ¬ ∃ g ∈ M, IsZFSurjection A B g) :
    let B_tot := (zfRange famB).sUnion
    let V := g6Verts x B_tot; let E := g6Edges M x famB B_tot
    V ∈ M ∧ E ∈ M ∧ IsZFGraph V E ∧
      (x.Nonempty → (∅ : ZFSet.{u}) ∉ x → Nontrivial ↥V) ∧
      ((∅ : ZFSet.{u}) ∉ x → IsZFConnected V E) ∧ IsZFBipartite M V E ∧
      ((∀ A ∈ x, Finite ↥A) → (∀ A ∈ x, ∀ B, ZFSet.pair A B ∈ famB → Finite ↥B) →
        (∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) → IsZFRayless M V E) ∧
      ((∅ : ZFSet.{u}) ∉ x → (∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) →
        HasMinimalEdgeCover M V E → HasChoiceFunc M x) := by
  intro B_tot V E
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfBM : zfRange famB ∈ M := zfRange_mem hM hfamBM
  have hrfRM : zfRange famR ∈ M := zfRange_mem hM hfamRM
  have hBM : B_tot ∈ M := hrud.sUnion_mem hrfBM
  have hxUM : x.sUnion ∈ M := hrud.sUnion_mem hxM
  have hBUxM : B_tot ∪ x.sUnion ∈ M := hrud.union_mem hBM hxUM
  have htM : g6Center x B_tot ∈ M := hrud.pair_mem hBUxM hrud.empty_mem
  have hVM : V ∈ M := hrud.insert_mem htM hBUxM
  have hPM : V.powerset.sep (· ∈ M) ∈ M := hM.satisfiesPowerset V hVM
  have hEM : E ∈ M := sep_mem_isDef hM hPM <|
    ((dtConst hxUM).bex htr <| (dtVar 1).eq ((dtVar 0).upair hM (dtConst htM))).or <|
    (dtConst hxM).bex htr <| (dtConst hrfBM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamBM)).and <|
      (dtVar 1).bex htr <| (dtVar 1).bex htr <| (dtVar 4).eq ((dtVar 1).upair hM (dtVar 0))
  have ht_notMem : g6Center x B_tot ∉ B_tot ∪ x.sUnion := pair_notMem_left _ ∅
  have hBx_disj : ∀ {b a}, b ∈ B_tot → a ∈ x.sUnion → b ≠ a := fun {b _} hb ha heq ↦
    ZFSet.notMem_empty b (hdisjB ▸ ZFSet.mem_inter.mpr ⟨hb, heq ▸ ha⟩)
  have hmemV_a : ∀ {a}, a ∈ x.sUnion → a ∈ V := fun ha ↦
    ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inr ha))
  have hmemV_b : ∀ {b}, b ∈ B_tot → b ∈ V := fun hb ↦
    ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl hb))
  have hupair_P : ∀ {u v}, u ∈ V → v ∈ V → ({u, v} : ZFSet.{u}) ∈ V.powerset.sep (· ∈ M) :=
    fun hu hv ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
      hrud.upair_mem (htr.mem_of_mem hVM hu) (htr.mem_of_mem hVM hv)⟩
  have hE1 : ∀ {a}, a ∈ x.sUnion → ({a, g6Center x B_tot} : ZFSet.{u}) ∈ E := fun {a} ha ↦
    ZFSet.mem_sep.mpr ⟨hupair_P (hmemV_a ha) (ZFSet.mem_insert _ _), Or.inl ⟨a, ha, rfl⟩⟩
  have hE2 : ∀ {A B a b}, A ∈ x → ZFSet.pair A B ∈ famB → a ∈ A → b ∈ B →
      ({a, b} : ZFSet.{u}) ∈ E := fun {A B a b} hA hAB ha hb ↦
    ZFSet.mem_sep.mpr ⟨hupair_P (hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩))
        (hmemV_b (ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨A, hAB⟩, hb⟩)),
      Or.inr ⟨A, hA, B, mem_zfRange.mpr ⟨A, hAB⟩, hAB, a, ha, b, hb, rfl⟩⟩
  have hG : IsZFGraph V E := isZFGraph_iff.mpr fun e he ↦ by
    obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp he
    rcases hcond with ⟨a, ha, rfl⟩ | ⟨A, hA, B, hBR, _, a, ha, b, hb, rfl⟩
    · exact ⟨a, hmemV_a ha, g6Center x B_tot, ZFSet.mem_insert _ _,
        fun h ↦ ht_notMem (h ▸ ZFSet.mem_union.mpr (.inr ha)), rfl⟩
    · have haU := ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩
      have hbB := ZFSet.mem_sUnion.mpr ⟨B, hBR, hb⟩
      exact ⟨a, hmemV_a haU, b, hmemV_b hbB, (hBx_disj hbB haU).symm, rfl⟩
  have hnt : x.Nonempty → (∅ : ZFSet.{u}) ∉ x → Nontrivial ↥V := fun ⟨A, hA⟩ h0x ↦ by
    obtain ⟨a, ha⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left fun h ↦ h0x (h ▸ hA)
    have haU := ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩
    exact ⟨⟨⟨a, hmemV_a haU⟩, ⟨g6Center x B_tot, ZFSet.mem_insert _ _⟩, fun h ↦ ht_notMem
      ((show g6Center x B_tot = a from (congrArg Subtype.val h).symm) ▸
        ZFSet.mem_union.mpr (.inr haU))⟩⟩
  have hbip : IsZFBipartite M V E := by
    let V₀ := insert (g6Center x B_tot) B_tot
    refine isZFBipartite_iff.mpr ⟨V₀, hrud.insert_mem htM hBM, x.sUnion, hxUM, ?_, ?_, ?_, ?_⟩
    · ext z; simp [V₀, V, g6Verts, ZFSet.mem_insert_iff, ZFSet.mem_union, or_assoc]
    · ext z; simp only [V₀, ZFSet.mem_inter, ZFSet.mem_insert_iff, ZFSet.notMem_empty, iff_false]
      rintro ⟨rfl | hzB, hzx⟩
      · exact ht_notMem (ZFSet.mem_union.mpr (.inr hzx))
      · exact hBx_disj hzB hzx rfl
    · intro u hu v hv _ hadj
      have hu' : u.1 ∈ V₀ := mem_toVertexSubset.mp hu
      have hv' : v.1 ∈ V₀ := mem_toVertexSubset.mp hv
      have hnot : ∀ {w}, w ∈ ({u.1, v.1} : ZFSet.{u}) → w ∈ V₀ := fun hw ↦
        (ZFSet.mem_insert_iff.mp hw).elim (· ▸ hu') (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv')
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp hadj).2
      rcases hcond with ⟨a, haU, hp⟩ | ⟨A, hA, _, _, _, a, ha, _, _, hp⟩
      · have hain : a ∈ ({u.1, v.1} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
        rcases ZFSet.mem_insert_iff.mp (hnot hain) with haT | haB
        · exact ht_notMem (haT ▸ ZFSet.mem_union.mpr (.inr haU))
        · exact hBx_disj haB haU rfl
      · have haU := ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩
        have hain : a ∈ ({u.1, v.1} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
        rcases ZFSet.mem_insert_iff.mp (hnot hain) with haT | haB
        · exact ht_notMem (haT ▸ ZFSet.mem_union.mpr (.inr haU))
        · exact hBx_disj haB haU rfl
    · intro u hu v hv _ hadj
      have hu' : u.1 ∈ x.sUnion := mem_toVertexSubset.mp hu
      have hv' : v.1 ∈ x.sUnion := mem_toVertexSubset.mp hv
      have hnot : ∀ {w}, w ∈ ({u.1, v.1} : ZFSet.{u}) → w ∈ x.sUnion := fun hw ↦
        (ZFSet.mem_insert_iff.mp hw).elim (· ▸ hu') (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv')
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp hadj).2
      rcases hcond with ⟨_, _, hp⟩ | ⟨_, _, B, hBR, _, _, _, b, hb, hp⟩
      · have htin : g6Center x B_tot ∈ ({u.1, v.1} : ZFSet.{u}) :=
          hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
        exact ht_notMem (ZFSet.mem_union.mpr (.inr (hnot htin)))
      · have hbin : b ∈ ({u.1, v.1} : ZFSet.{u}) :=
          hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
        exact hBx_disj (ZFSet.mem_sUnion.mpr ⟨B, hBR, hb⟩) (hnot hbin) rfl
  have hconn : (∅ : ZFSet.{u}) ∉ x → IsZFConnected V E := fun h0x ↦ by
    let tV : ↥V := ⟨g6Center x B_tot, ZFSet.mem_insert _ _⟩
    have hadj_a : ∀ {a} (ha : a ∈ x.sUnion), (zfSimpleGraph V E).Adj ⟨a, hmemV_a ha⟩ tV :=
      fun {a} ha ↦ zfSimpleGraph_adj.mpr ⟨fun h ↦ ht_notMem
        ((show g6Center x B_tot = a from (congrArg Subtype.val h).symm) ▸
          ZFSet.mem_union.mpr (.inr ha)),
        hE1 ha⟩
    have hreach : ∀ v : ↥V, (zfSimpleGraph V E).Reachable v tV := fun v ↦ by
      rcases ZFSet.mem_insert_iff.mp v.2 with hv | hv
      · exact (Subtype.ext hv : v = tV) ▸ .refl _
      · rcases ZFSet.mem_union.mp hv with hvB | hvx
        · obtain ⟨B, hBR, hvB⟩ := ZFSet.mem_sUnion.mp hvB
          obtain ⟨A, hAB⟩ := mem_zfRange.mp hBR
          have hAx := (ZFSet.pair_mem_prod.mp (hfB.1 hAB)).1
          obtain ⟨a, haA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left fun h ↦ h0x (h ▸ hAx)
          have haU := ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩
          have hadj : (zfSimpleGraph V E).Adj v ⟨a, hmemV_a haU⟩ := zfSimpleGraph_adj.mpr
            ⟨fun h ↦ hBx_disj (ZFSet.mem_sUnion.mpr ⟨B, hBR, hvB⟩) haU (congrArg Subtype.val h),
              upair_comm_ac _ _ ▸ hE2 hAx hAB haA hvB⟩
          exact hadj.reachable.trans (hadj_a haU).reachable
        · exact (Subtype.ext rfl : v = ⟨v.1, hmemV_a hvx⟩) ▸ (hadj_a hvx).reachable
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨tV⟩⟩
  refine ⟨hVM, hEM, hG, hnt, hconn, hbip,
      fun hfinA hfinB hdisjA ↦ isZFRayless_iff.mpr fun hray ↦ ?_, fun h0x hdisjA hEC ↦ ?_⟩
  · obtain ⟨r, hr, _⟩ := hasZFRay_iff.mp hray; rw [SimpleGraph.isRay_iff] at hr
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ n ≥ k₀, (r n).1 ≠ g6Center x B_tot := by
      by_cases hex : ∃ k, (r k).1 = g6Center x B_tot
      · obtain ⟨k, hk⟩ := hex
        exact ⟨k + 1, fun n hn heq ↦ by have := hr.1 (Subtype.ext (heq.trans hk.symm)); omega⟩
      · exact ⟨0, fun n _ heq ↦ hex ⟨n, heq⟩⟩
    have hrk₀ : (r k₀).1 ∈ B_tot ∪ x.sUnion :=
      (ZFSet.mem_insert_iff.mp (r k₀).2).resolve_left (hk₀ k₀ le_rfl)
    obtain ⟨A₀, hA₀x, B₀, hA₀B₀, hrk₀_mem⟩ : ∃ A₀ ∈ x, ∃ B₀, ZFSet.pair A₀ B₀ ∈ famB ∧
        (r k₀).1 ∈ A₀ ∪ B₀ := by
      rcases ZFSet.mem_union.mp hrk₀ with hB | hA
      · obtain ⟨B₀, hBR, hmemB⟩ := ZFSet.mem_sUnion.mp hB
        obtain ⟨A₀, hAB₀⟩ := mem_zfRange.mp hBR
        exact ⟨A₀, (ZFSet.pair_mem_prod.mp (hfB.1 hAB₀)).1, B₀, hAB₀,
          ZFSet.mem_union.mpr (.inr hmemB)⟩
      · obtain ⟨A₀, hAx, hmemA⟩ := ZFSet.mem_sUnion.mp hA
        obtain ⟨B₀, hAB₀, _⟩ := hfB.2 A₀ hAx
        exact ⟨A₀, hAx, B₀, hAB₀, ZFSet.mem_union.mpr (.inl hmemA)⟩
    have hstep : ∀ {u v : ZFSet.{u}}, u ∈ A₀ ∪ B₀ → v ≠ g6Center x B_tot →
        ({u, v} : ZFSet.{u}) ∈ E → v ∈ A₀ ∪ B₀ := by
      intro u v hu hvnt huvE
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp huvE
      rcases hcond with ⟨a, _, hp⟩ | ⟨A, hAx, B, hBR, hAB, a, haA, b, hbB, hp⟩
      · rcases upair_eq_iff_ac.mp hp with ⟨_, rfl⟩ | ⟨hut, _⟩
        · exact (hvnt rfl).elim
        · exact (ht_notMem (hut ▸ (ZFSet.mem_union.mp hu).elim
            (fun h ↦ ZFSet.mem_union.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A₀, hA₀x, h⟩)))
            (fun h ↦ ZFSet.mem_union.mpr (.inl
              (ZFSet.mem_sUnion.mpr ⟨B₀, mem_zfRange.mpr ⟨A₀, hA₀B₀⟩, h⟩))))).elim
      · have hAA₀ : A = A₀ := by
          rcases upair_eq_iff_ac.mp hp with ⟨hua, _⟩ | ⟨hub, _⟩
          · have haA₀ : a ∈ A₀ := (ZFSet.mem_union.mp (hua ▸ hu)).resolve_right fun h ↦
              hBx_disj (ZFSet.mem_sUnion.mpr ⟨B₀, mem_zfRange.mpr ⟨A₀, hA₀B₀⟩, h⟩)
                (ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩) rfl
            by_contra hne
            exact ZFSet.notMem_empty a
              (hdisjA A hAx A₀ hA₀x hne ▸ ZFSet.mem_inter.mpr ⟨haA, haA₀⟩)
          · have hbB₀ : b ∈ B₀ := (ZFSet.mem_union.mp (hub ▸ hu)).resolve_left fun h ↦
              hBx_disj (ZFSet.mem_sUnion.mpr ⟨B, hBR, hbB⟩)
                (ZFSet.mem_sUnion.mpr ⟨A₀, hA₀x, h⟩) rfl
            by_contra hne
            exact ZFSet.notMem_empty b
              (hpdisjB A hAx A₀ hA₀x hne B B₀ hAB hA₀B₀ ▸ ZFSet.mem_inter.mpr ⟨hbB, hbB₀⟩)
        subst hAA₀; obtain rfl := (hfB.2 A hA₀x).unique hAB hA₀B₀
        rcases upair_eq_iff_ac.mp hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ZFSet.mem_union.mpr (.inr hbB)
        · exact ZFSet.mem_union.mpr (.inl haA)
    have hstay : ∀ n : ℕ, (r (k₀ + n)).1 ∈ A₀ ∪ B₀ := by
      intro n; induction n with
      | zero => exact hrk₀_mem
      | succ k ih =>
          rw [← Nat.add_assoc]
          exact hstep ih (hk₀ (k₀ + k + 1) (by omega)) (zfSimpleGraph_adj.mp (hr.2 (k₀ + k))).2
    have _ : Finite ↥A₀ := hfinA A₀ hA₀x
    have _ : Finite ↥B₀ := hfinB A₀ hA₀x B₀ hA₀B₀
    have _ : Finite ↥(A₀ ∪ B₀) := Finite.of_surjective
      (Sum.elim (fun a : ↥A₀ ↦ (⟨a.1, ZFSet.mem_union.mpr (.inl a.2)⟩ : ↥(A₀ ∪ B₀)))
        (fun b : ↥B₀ ↦ ⟨b.1, ZFSet.mem_union.mpr (.inr b.2)⟩))
      fun ⟨z, hz⟩ ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ ⟨.inl ⟨z, h⟩, rfl⟩)
        (fun h ↦ ⟨.inr ⟨z, h⟩, rfl⟩)
    have _ : Infinite ↥(A₀ ∪ B₀) := Infinite.of_injective
      (fun n : ℕ ↦ (⟨(r (k₀ + n)).1, hstay n⟩ : ↥(A₀ ∪ B₀))) fun m n hmn ↦ by
        have := hr.1 (Subtype.ext (congrArg (fun z : ↥(A₀ ∪ B₀) ↦ z.1) hmn)); omega
    exact not_finite ↥(A₀ ∪ B₀)
  · obtain ⟨C, hC⟩ := hasMinimalEdgeCover_iff.mp hEC
    obtain ⟨hecC, _⟩ := isZFMinimalEdgeCover_iff.mp hC
    obtain ⟨hCM, hCE, hcov⟩ := isZFEdgeCover_iff.mp hecC
    have huniq_deg : ∀ {A B b₁ b₂ a₁ a₂}, A ∈ x → ZFSet.pair A B ∈ famB → b₁ ∈ B → b₂ ∈ B →
        b₁ ≠ b₂ → a₁ ∈ A → a₂ ∈ A → ({a₁, b₁} : ZFSet.{u}) ∈ C →
        ({a₁, b₂} : ZFSet.{u}) ∈ C → ({a₂, b₁} : ZFSet.{u}) ∈ C → a₁ = a₂ := by
      intro A B b₁ b₂ a₁ a₂ hAx hAB hb₁ hb₂ hne_b ha₁ ha₂ h₁₁ h₁₂ h₂₁
      by_contra hne_a
      have ha₁B : a₁ ∈ x.sUnion := ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₁⟩
      have ha₂B : a₂ ∈ x.sUnion := ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₂⟩
      have hb₁B : b₁ ∈ B_tot := ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨A, hAB⟩, hb₁⟩
      have he₁_ne : ({a₁, b₂} : ZFSet.{u}) ≠ {a₁, b₁} := fun h ↦
        (upair_eq_iff_ac.mp h).elim (fun ⟨_, hbb⟩ ↦ hne_b hbb.symm)
          fun ⟨hab, _⟩ ↦ hBx_disj hb₁B ha₁B hab.symm
      have he₂_ne : ({a₂, b₁} : ZFSet.{u}) ≠ {a₁, b₁} := fun h ↦
        (upair_eq_iff_ac.mp h).elim (fun ⟨haa, _⟩ ↦ hne_a haa.symm)
          fun ⟨hab, _⟩ ↦ hBx_disj hb₁B ha₂B hab.symm
      exact not_both_other_incident_of_mem_minimalEdgeCover hM hG hC h₁₁
        ⟨⟨{a₁, b₂}, h₁₂, he₁_ne, ZFSet.mem_insert _ _⟩,
         ⟨{a₂, b₁}, h₂₁, he₂_ne, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)⟩⟩
    have hex_pair : ∀ A ∈ x, ∀ B R, ZFSet.pair A B ∈ famB → ZFSet.pair A R ∈ famR →
        ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ ∃ a ∈ A,
          ({a, b₁} : ZFSet.{u}) ∈ C ∧ ({a, b₂} : ZFSet.{u}) ∈ C := by
      intro A hAx B R hAB hAR
      have hAM : A ∈ M := htr.mem_of_mem hxM hAx
      have hBM : B ∈ M := ZFSet.pair_right_mem htr (htr.mem_of_mem hfamBM hAB)
      obtain ⟨hBne, _, _, hnosurj⟩ := hfib A hAx B R hAB hAR
      have hBnon : B.Nonempty := (ZFSet.eq_empty_or_nonempty B).resolve_left hBne
      let P_A := A.powerset.sep (· ∈ M) \ {∅}
      have hPAM : P_A ∈ M := hrud.sdiff_mem (hM.satisfiesPowerset A hAM)
        (hrud.singleton_mem hrud.empty_mem)
      let fA := (B.prod P_A).sep fun p ↦ ∃ b ∈ B, ∃ S ∈ P_A, p = ZFSet.pair b S ∧
        (∀ a ∈ S, a ∈ A ∧ ({a, b} : ZFSet.{u}) ∈ C) ∧
        (∀ a ∈ A, ({a, b} : ZFSet.{u}) ∈ C → a ∈ S)
      have hfAM : fA ∈ M := sep_mem_isDef hM (hrud.prod_mem hBM hPAM) <|
        (dtConst hBM).bex htr <| (dtConst hPAM).bex htr <|
          ((dtVar 2).eq ((dtVar 1).pair hM (dtVar 0))).and <|
          ((dtVar 0).ball htr (((dtVar 0).mem (dtConst hAM)).and
            (((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM)))).and <|
          ((dtConst hAM).ball htr
            ((((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM)).imp ((dtVar 0).mem (dtVar 1))))
      have hSb_mem : ∀ {b}, b ∈ B → A.sep (fun a ↦ ({a, b} : ZFSet.{u}) ∈ C) ∈ P_A := by
        intro b hbB
        have hbM : b ∈ M := htr.mem_of_mem hBM hbB
        have hbBtot : b ∈ B_tot := ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨A, hAB⟩, hbB⟩
        refine ZFSet.mem_sdiff.mpr ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset,
          sep_mem_isDef hM hAM (((dtVar 0).upair hM (dtConst hbM)).mem (dtConst hCM))⟩,
          fun h0 ↦ ?_⟩
        obtain ⟨s, hsC, hbs⟩ := (isEdgeCover_iff _ _).mp hcov |>.2 ⟨b, hmemV_b hbBtot⟩
        obtain ⟨u, v, _, rfl, huvC⟩ := mem_toEdgeSym2Set.mp hsC
        obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (hCE huvC)
        have hbuv : b ∈ ({u.1, v.1} : ZFSet.{u}) := mem_sym2_val hbs
        rcases hcond with ⟨a, haU, hp⟩ | ⟨A', hA'x, B', hB'R, hA'B', a, haA', b', hb'B', hp⟩
        · rcases ZFSet.mem_insert_iff.mp (hp ▸ hbuv) with hba | hbt
          · exact hBx_disj hbBtot haU hba
          · exact ht_notMem
              ((ZFSet.mem_singleton.mp hbt).symm ▸ ZFSet.mem_union.mpr (.inl hbBtot))
        · have hbb' : b = b' := (ZFSet.mem_insert_iff.mp (hp ▸ hbuv)).elim
            (fun h ↦ (hBx_disj hbBtot (ZFSet.mem_sUnion.mpr ⟨A', hA'x, haA'⟩) h).elim)
            ZFSet.mem_singleton.mp
          have hAA' : A = A' := by
            by_contra hne
            exact ZFSet.notMem_empty b
              (hpdisjB A hAx A' hA'x hne B B' hAB hA'B' ▸ ZFSet.mem_inter.mpr ⟨hbB, hbb' ▸ hb'B'⟩)
          subst hAA'
          exact ZFSet.notMem_empty a (ZFSet.mem_singleton.mp h0 ▸
            ZFSet.mem_sep.mpr ⟨haA', hbb' ▸ hp ▸ huvC⟩)
      have hfA : ZFSet.IsFunc B P_A fA := ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun b hbB ↦ by
        let Sb := A.sep fun a ↦ ({a, b} : ZFSet.{u}) ∈ C
        have hSbPA := hSb_mem hbB
        refine ⟨Sb, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hbB, hSbPA⟩, b, hbB, Sb, hSbPA,
          rfl, fun _ ha ↦ ZFSet.mem_sep.mp ha, fun a ha hac ↦ ZFSet.mem_sep.mpr ⟨ha, hac⟩⟩, ?_⟩
        intro S' hS'
        obtain ⟨_, b', _, S'', _, hp, hS'1, hS'2⟩ := ZFSet.mem_sep.mp hS'
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
        exact ZFSet.ext fun a ↦ ⟨fun ha ↦ ZFSet.mem_sep.mpr (hS'1 a ha),
          fun ha ↦ hS'2 a (ZFSet.mem_sep.mp ha).1 (ZFSet.mem_sep.mp ha).2⟩⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hne_b, S₁, S₂, h₁, h₂, a, ha⟩ :=
        exists_ne_inter_nonempty_of_no_surjection hM hAM hBM hBnon
          (fun ⟨g, hgM, hg⟩ ↦ hnosurj ⟨g, hgM, isZFSurjection_iff.mpr hg⟩) hfAM hfA
      obtain ⟨_, b₁', _, S₁', _, hp₁, hS₁, _⟩ := ZFSet.mem_sep.mp h₁
      obtain ⟨_, b₂', _, S₂', _, hp₂, hS₂, _⟩ := ZFSet.mem_sep.mp h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₂
      obtain ⟨ha₁, ha₂⟩ := ZFSet.mem_inter.mp ha
      exact ⟨b₁, hb₁, b₂, hb₂, hne_b, a, (hS₁ a ha₁).1, (hS₁ a ha₁).2, (hS₂ a ha₂).2⟩
    let R6 : ZFSet.{u} → ZFSet.{u} → Prop := fun A a ↦
      ∃ B ∈ zfRange famB, ∃ R ∈ zfRange famR, ZFSet.pair A B ∈ famB ∧ ZFSet.pair A R ∈ famR ∧
        ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ ({a, b₁} : ZFSet.{u}) ∈ C ∧ ({a, b₂} : ZFSet.{u}) ∈ C ∧
          ∀ b₁' ∈ B, ∀ b₂' ∈ B, b₁' ≠ b₂' →
            (∃ a' ∈ A, ({a', b₁'} : ZFSet.{u}) ∈ C ∧ ({a', b₂'} : ZFSet.{u}) ∈ C) →
            (ZFSet.pair b₁ b₁' ∈ R ∨ (b₁ = b₁' ∧ (ZFSet.pair b₂ b₂' ∈ R ∨ b₂ = b₂')))
    have hR6 : ZFClass.IsDef M 2 (fun xs ↦ R6 (xs 1).1 (xs 0).1) :=
      (dtConst hrfBM).bex htr <| (dtConst hrfRM).bex htr <|
        (((dtVar 3).pair hM (dtVar 1)).mem (dtConst hfamBM)).and <|
        (((dtVar 3).pair hM (dtVar 0)).mem (dtConst hfamRM)).and <|
        (dtVar 1).bex htr <| (dtVar 2).bex htr <|
          ((dtVar 1).eq (dtVar 0)).not.and <|
          (((dtVar 4).upair hM (dtVar 1)).mem (dtConst hCM)).and <|
          (((dtVar 4).upair hM (dtVar 0)).mem (dtConst hCM)).and <|
          (dtVar 3).ball htr <| (dtVar 4).ball htr <| ((dtVar 1).eq (dtVar 0)).not.imp <|
            ((dtVar 7).bex htr <| (((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM)).and
              (((dtVar 0).upair hM (dtVar 1)).mem (dtConst hCM))).imp <|
            (((dtVar 3).pair hM (dtVar 1)).mem (dtVar 4)).or <|
              ((dtVar 3).eq (dtVar 1)).and <|
                (((dtVar 2).pair hM (dtVar 0)).mem (dtVar 4)).or ((dtVar 2).eq (dtVar 0))
    refine choice_of_existsUnique_def_rel hM hxM hR6 fun A hAx ↦ ?_
    obtain ⟨B, hAB, _⟩ := hfB.2 A hAx; obtain ⟨R, hAR, _⟩ := hfR.2 A hAx
    obtain ⟨_, _, hwo, _⟩ := hfib A hAx B R hAB hAR
    let Good : ZFSet.{u} → ZFSet.{u} → Prop := fun u v ↦ u ≠ v ∧
      ∃ a' ∈ A, ({a', u} : ZFSet.{u}) ∈ C ∧ ({a', v} : ZFSet.{u}) ∈ C
    obtain ⟨u₀, hu₀B, v₀, hv₀B, hGood₀⟩ := hex_pair A hAx B R hAB hAR
    let S₁ : Set ↥B := {u : ↥B | ∃ v : ↥B, Good u.1 v.1}
    obtain ⟨b₁, hb₁S, hb₁min⟩ := WellFounded.isWellOrder_iff_exists_not_lt_and_eq_or_gt.mp hwo
      S₁ ⟨⟨u₀, hu₀B⟩, ⟨v₀, hv₀B⟩, hGood₀⟩
    let S₂ : Set ↥B := {v : ↥B | Good b₁.1 v.1}
    obtain ⟨b₂, hb₂S, hb₂min⟩ := WellFounded.isWellOrder_iff_exists_not_lt_and_eq_or_gt.mp hwo
      S₂ hb₁S
    obtain ⟨hb₁₂, a, haA, hab₁, hab₂⟩ := hb₂S
    have hR6a : R6 A a := ⟨B, mem_zfRange.mpr ⟨A, hAB⟩, R, mem_zfRange.mpr ⟨A, hAR⟩,
      hAB, hAR, b₁.1, b₁.2, b₂.1, b₂.2, hb₁₂, hab₁, hab₂, fun b₁' hb₁' b₂' hb₂' hne hex ↦ by
        rcases (hb₁min ⟨b₁', hb₁'⟩ ⟨⟨b₂', hb₂'⟩, hne, hex⟩).2 with hEq₁ | hlt₁
        · exact Or.inr ⟨congrArg Subtype.val hEq₁,
            (hb₂min ⟨b₂', hb₂'⟩ ⟨Subtype.ext (congrArg Subtype.val hEq₁) ▸ hne,
              Subtype.ext (congrArg Subtype.val hEq₁) ▸ hex⟩).2.elim
              (fun h ↦ Or.inr (congrArg Subtype.val h)) fun h ↦ Or.inl h⟩
        · exact Or.inl hlt₁⟩
    refine ⟨a, ⟨haA, hR6a⟩, fun a' ⟨ha'A, hR6a'⟩ ↦ ?_⟩
    obtain ⟨B', _, R', _, hAB', hAR', b₁', hb₁'B, b₂', hb₂'B, hb'ne, ha'b₁, ha'b₂, hmin'⟩ := hR6a'
    have hBB' : B' = B := (hfB.2 A hAx).unique hAB' hAB
    have hRR' : R' = R := (hfR.2 A hAx).unique hAR' hAR
    rw [hBB'] at hb₁'B hb₂'B hmin'
    rw [hRR'] at hmin'
    have hasymm : ∀ {u v : ↥B}, ZFSet.pair u.1 v.1 ∈ R → ZFSet.pair v.1 u.1 ∈ R → False :=
      fun h1 h2 ↦ hwo.wf.asymm.asymm _ _ h1 h2
    have h12 := (hb₁min ⟨b₁', hb₁'B⟩ ⟨⟨b₂', hb₂'B⟩, hb'ne, a', ha'A, ha'b₁, ha'b₂⟩).2
    have h21 := hmin' b₁.1 b₁.2 b₂.1 b₂.2 hb₁₂ ⟨a, haA, hab₁, hab₂⟩
    have hb₁Eq : b₁.1 = b₁' := by
      rcases h12 with hEq | hlt₁
      · exact congrArg Subtype.val hEq
      · rcases h21 with hlt₂ | ⟨heq, _⟩
        · exact (hasymm hlt₁ hlt₂).elim
        · exact heq.symm
    have h12' := (hb₂min ⟨b₂', hb₂'B⟩ ⟨hb₁Eq ▸ hb'ne, a', ha'A, hb₁Eq ▸ ha'b₁, ha'b₂⟩).2
    have h21' : ZFSet.pair b₂' b₂.1 ∈ R ∨ b₂' = b₂.1 := h21.elim
      (fun hlt ↦ (hasymm (u := b₁) (v := b₁) (hb₁Eq ▸ hlt) (hb₁Eq ▸ hlt)).elim) (·.2)
    have hb₂Eq : b₂.1 = b₂' := by
      rcases h12' with hEq | hlt₁
      · exact congrArg Subtype.val hEq
      · exact h21'.elim (fun hlt₂ ↦ (hasymm hlt₁ hlt₂).elim) Eq.symm
    exact huniq_deg hAx hAB b₁.2 b₂.2 hb₁₂ ha'A haA (hb₁Eq ▸ ha'b₁) (hb₂Eq ▸ ha'b₂) hab₁

/-- **Remark 6.2** (repaired with `Nontrivial ↥V`): if every connected bipartite graph in `M` on
at least two vertices has a minimal edge cover in `M`, then `M` satisfies `AC`. -/
theorem remark_6_2_repaired (hM : M.IsZFModel)
    (h : SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M) : M.SatisfiesChoice := by
  rw [satisfiesChoice_iff_forall_disjoint_set hM]; intro x hxM h0x hdisj
  rcases ZFSet.eq_empty_or_nonempty x with rfl | hxne
  · exact hasChoiceFunc_empty hM
  · obtain ⟨hidM, hidFn, hidRange, hidPair, _⟩ := idFam_props hM hxM
    obtain ⟨famB, hfamBM, famR, hfamRM, hfB, hfR, hdisjB, hpdisjB, hfib⟩ :=
      exists_disjoint_wellOrdered_no_surjection_family hM hxM hidM hidFn
    rw [hidRange] at hdisjB
    obtain ⟨hVM, hEM, hG, hnt, hconn, hbip, _, hchoice⟩ := g6_of_families hM hxM hfamBM hfamRM
      hfB hfR hdisjB hpdisjB fun A hAx B R hAB hAR ↦
        let h := hfib A hAx A B R (hidPair A hAx) hAB hAR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
    exact hchoice h0x hdisj (h _ hVM _ hEM hG (hnt hxne h0x) (hconn h0x) hbip)

/-- **Remark 6.5 (3)** (repaired with `Nontrivial ↥V`): if every connected rayless graph in `M` on
at least two vertices has a minimal edge cover in `M`, then `M` satisfies
$\mathsf{AC}_{\mathrm{fin}}$. -/
theorem remark_6_5_three_repaired (hM : M.IsZFModel)
    (h : SatisfiesNontrivialRaylessMinimalEdgeCover M) : SatisfiesACFin M := by
  rw [satisfiesACFin_iff_forall_disjoint_set hM]; intro x hxM h0x hfin hdisj
  rcases ZFSet.eq_empty_or_nonempty x with rfl | hxne
  · exact hasChoiceFunc_empty hM
  · obtain ⟨hidM, hidFn, hidRange, hidPair, hidMem⟩ := idFam_props hM hxM
    obtain ⟨famB, hfamBM, famR, hfamRM, hfB, hfR, hdisjB, hpdisjB, hfib⟩ :=
      exists_disjoint_finite_wellOrdered_no_surjection_family hM hxM hidM hidFn
        fun i _ A hA ↦ (hidMem _ _ hA).2 ▸ hfin i (hidMem _ _ hA).1
    rw [hidRange] at hdisjB
    obtain ⟨hVM, hEM, hG, hnt, hconn, _, hray, hchoice⟩ := g6_of_families hM hxM hfamBM hfamRM
      hfB hfR hdisjB hpdisjB fun A hAx B R hAB hAR ↦
        let h := hfib A hAx A B R (hidPair A hAx) hAB hAR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    have hfinB : ∀ A ∈ x, ∀ B, ZFSet.pair A B ∈ famB → Finite ↥B := fun A hAx B hAB ↦
      let ⟨R, hAR, _⟩ := hfR.2 A hAx; (hfib A hAx A B R (hidPair A hAx) hAB hAR).2.2.2.1
    exact hchoice h0x hdisj (h _ hVM _ hEM hG (hnt hxne h0x) (hconn h0x) (hray hfin hfinB hdisj))

/-! ### 6. Remark 6.3, Theorem 6.4, and Remark 6.5: Graph $G_7$ and Choice Equivalences -/

private def g7Targets (x : ZFSet.{u}) : ZFSet.{u} := ({x.sUnion} : ZFSet.{u}).prod x

private def g7Center (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (x.sUnion ∪ g7Targets x) ∅

private def g7Verts (x : ZFSet.{u}) : ZFSet.{u} := insert (g7Center x) (x.sUnion ∪ g7Targets x)

private def g7Edges (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ((g7Verts x).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ A ∈ x, ∃ a ∈ A, e = {ZFSet.pair x.sUnion A, a}) ∨
    (∃ A ∈ x, e = {g7Center x, ZFSet.pair x.sUnion A})

private lemma g7_props (hM : M.IsZFModel) (hxM : x ∈ M) :
    g7Verts x ∈ M ∧ g7Edges M x ∈ M ∧ IsZFGraph (g7Verts x) (g7Edges M x) ∧
      IsZFConnected (g7Verts x) (g7Edges M x) ∧ IsZFBipartite M (g7Verts x) (g7Edges M x) ∧
      ((∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) → IsZFRayless M (g7Verts x) (g7Edges M x)) ∧
      ((∅ : ZFSet.{u}) ∉ x → (∀ A ∈ x, ∀ B ∈ x, A ≠ B → A ∩ B = ∅) →
        HasMaximalMatching M (g7Verts x) (g7Edges M x) → HasChoiceFunc M x) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hxUM : x.sUnion ∈ M := hrud.sUnion_mem hxM
  have htargM : g7Targets x ∈ M := hrud.prod_mem (hrud.singleton_mem hxUM) hxM
  have hxUtM : x.sUnion ∪ g7Targets x ∈ M := hrud.union_mem hxUM htargM
  have htM : g7Center x ∈ M := hrud.pair_mem hxUtM hrud.empty_mem
  have hVM : g7Verts x ∈ M := hrud.insert_mem htM hxUtM
  have hPM : (g7Verts x).powerset.sep (· ∈ M) ∈ M := hM.satisfiesPowerset _ hVM
  have hEM : g7Edges M x ∈ M := sep_mem_isDef hM hPM <|
    ((dtConst hxM).bex htr <| (dtVar 0).bex htr <|
      (dtVar 2).eq (((dtConst hxUM).pair hM (dtVar 1)).upair hM (dtVar 0))).or <|
    ((dtConst hxM).bex htr <|
      (dtVar 1).eq ((dtConst htM).upair hM ((dtConst hxUM).pair hM (dtVar 0))))
  have ht_notMem : g7Center x ∉ x.sUnion ∪ g7Targets x := pair_notMem_left _ ∅
  have htA_notMem : ∀ {A : ZFSet.{u}}, ZFSet.pair x.sUnion A ∉ x.sUnion := fun {A} ↦
    pair_notMem_left x.sUnion A
  have htarg_disj : ∀ {z}, z ∈ g7Targets x → z ∉ x.sUnion := fun hz ↦ by
    obtain ⟨u, hu, _, _, rfl⟩ := ZFSet.mem_prod.mp hz
    exact ZFSet.mem_singleton.mp hu ▸ htA_notMem
  have hmemV_a : ∀ {a}, a ∈ x.sUnion → a ∈ g7Verts x := fun ha ↦
    ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl ha))
  have hmemV_tA : ∀ {A}, A ∈ x → ZFSet.pair x.sUnion A ∈ g7Verts x := fun hA ↦
    ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inr
      (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hA⟩)))
  have hupair_P : ∀ {u v}, u ∈ g7Verts x → v ∈ g7Verts x →
      ({u, v} : ZFSet.{u}) ∈ (g7Verts x).powerset.sep (· ∈ M) := fun hu hv ↦
    ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
      hrud.upair_mem (htr.mem_of_mem hVM hu) (htr.mem_of_mem hVM hv)⟩
  have hE1 : ∀ {A a}, A ∈ x → a ∈ A → ({ZFSet.pair x.sUnion A, a} : ZFSet.{u}) ∈ g7Edges M x :=
    fun {A a} hA ha ↦ ZFSet.mem_sep.mpr ⟨hupair_P (hmemV_tA hA)
      (hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩)), Or.inl ⟨A, hA, a, ha, rfl⟩⟩
  have hE2 : ∀ {A}, A ∈ x → ({g7Center x, ZFSet.pair x.sUnion A} : ZFSet.{u}) ∈ g7Edges M x :=
    fun {A} hA ↦ ZFSet.mem_sep.mpr
      ⟨hupair_P (ZFSet.mem_insert _ _) (hmemV_tA hA), Or.inr ⟨A, hA, rfl⟩⟩
  have hG : IsZFGraph (g7Verts x) (g7Edges M x) := isZFGraph_iff.mpr fun e he ↦ by
    obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp he
    rcases hcond with ⟨A, hA, a, ha, rfl⟩ | ⟨A, hA, rfl⟩
    · exact ⟨ZFSet.pair x.sUnion A, hmemV_tA hA, a, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩),
        fun h ↦ htA_notMem (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩), rfl⟩
    · exact ⟨g7Center x, ZFSet.mem_insert _ _, ZFSet.pair x.sUnion A, hmemV_tA hA, fun h ↦
        ht_notMem (h ▸ ZFSet.mem_union.mpr (.inr
          (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hA⟩))), rfl⟩
  have hconn : IsZFConnected (g7Verts x) (g7Edges M x) := by
    let tV : ↥(g7Verts x) := ⟨g7Center x, ZFSet.mem_insert _ _⟩
    have hadj_tA : ∀ {A} (hA : A ∈ x),
        (zfSimpleGraph (g7Verts x) (g7Edges M x)).Adj ⟨ZFSet.pair x.sUnion A, hmemV_tA hA⟩ tV :=
      fun {A} hA ↦ zfSimpleGraph_adj.mpr ⟨fun h ↦ ht_notMem
        ((show g7Center x = ZFSet.pair x.sUnion A from (congrArg Subtype.val h).symm) ▸
          ZFSet.mem_union.mpr (.inr
            (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hA⟩))),
        upair_comm_ac _ _ ▸ hE2 hA⟩
    have hreach : ∀ v : ↥(g7Verts x),
        (zfSimpleGraph (g7Verts x) (g7Edges M x)).Reachable v tV := fun v ↦ by
      rcases ZFSet.mem_insert_iff.mp v.2 with hv | hv
      · exact (Subtype.ext hv : v = tV) ▸ .refl _
      · rcases ZFSet.mem_union.mp hv with haU | htarg
        · obtain ⟨A, hAx, haA⟩ := ZFSet.mem_sUnion.mp haU
          have hadj : (zfSimpleGraph (g7Verts x) (g7Edges M x)).Adj v
              ⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩ := zfSimpleGraph_adj.mpr
            ⟨fun h ↦ htA_notMem (h ▸ haU), upair_comm_ac _ _ ▸ hE1 hAx haA⟩
          exact hadj.reachable.trans (hadj_tA hAx).reachable
        · obtain ⟨u, hu, A, hAx, hvEq⟩ := ZFSet.mem_prod.mp htarg
          obtain rfl := ZFSet.mem_singleton.mp hu
          exact (Subtype.ext hvEq : v = ⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩) ▸
            (hadj_tA hAx).reachable
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨tV⟩⟩
  have hbip : IsZFBipartite M (g7Verts x) (g7Edges M x) := by
    let V₀ := insert (g7Center x) x.sUnion
    refine isZFBipartite_iff.mpr ⟨V₀, hrud.insert_mem htM hxUM, g7Targets x, htargM,
      ?_, ?_, ?_, ?_⟩
    · ext z; simp [V₀, g7Verts, ZFSet.mem_insert_iff, ZFSet.mem_union, or_assoc]
    · ext z; simp only [V₀, ZFSet.mem_inter, ZFSet.mem_insert_iff, ZFSet.notMem_empty, iff_false]
      rintro ⟨rfl | hzx, hzt⟩
      · exact ht_notMem (ZFSet.mem_union.mpr (.inr hzt))
      · exact htarg_disj hzt hzx
    · intro u hu v hv _ hadj
      have hu' : u.1 ∈ V₀ := mem_toVertexSubset.mp hu
      have hv' : v.1 ∈ V₀ := mem_toVertexSubset.mp hv
      have hnot : ∀ {w}, w ∈ ({u.1, v.1} : ZFSet.{u}) → w ∈ V₀ := fun hw ↦
        (ZFSet.mem_insert_iff.mp hw).elim (· ▸ hu') (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv')
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp hadj).2
      rcases hcond with ⟨A, hA, _, _, hp⟩ | ⟨A, hA, hp⟩
      · have hpin : ZFSet.pair x.sUnion A ∈ ({u.1, v.1} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
        rcases ZFSet.mem_insert_iff.mp (hnot hpin) with h | h
        · exact ht_notMem (h ▸ ZFSet.mem_union.mpr
            (.inr (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hA⟩)))
        · exact htA_notMem h
      · have hpin : ZFSet.pair x.sUnion A ∈ ({u.1, v.1} : ZFSet.{u}) :=
          hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
        rcases ZFSet.mem_insert_iff.mp (hnot hpin) with h | h
        · exact ht_notMem (h ▸ ZFSet.mem_union.mpr
            (.inr (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hA⟩)))
        · exact htA_notMem h
    · intro u hu v hv _ hadj
      have hu' : u.1 ∈ g7Targets x := mem_toVertexSubset.mp hu
      have hv' : v.1 ∈ g7Targets x := mem_toVertexSubset.mp hv
      have hnot : ∀ {w}, w ∈ ({u.1, v.1} : ZFSet.{u}) → w ∈ g7Targets x := fun hw ↦
        (ZFSet.mem_insert_iff.mp hw).elim (· ▸ hu') (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv')
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp hadj).2
      rcases hcond with ⟨A, hA, a, ha, hp⟩ | ⟨_, _, hp⟩
      · have hain : a ∈ ({u.1, v.1} : ZFSet.{u}) :=
          hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
        exact htarg_disj (hnot hain) (ZFSet.mem_sUnion.mpr ⟨A, hA, ha⟩)
      · have htin : g7Center x ∈ ({u.1, v.1} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
        exact ht_notMem (ZFSet.mem_union.mpr (.inr (hnot htin)))
  refine ⟨hVM, hEM, hG, hconn, hbip, fun hdisj ↦ isZFRayless_iff.mpr fun hray ↦ ?_,
      fun h0x hdisj hMM ↦ ?_⟩
  · obtain ⟨r, hr, _⟩ := hasZFRay_iff.mp hray; rw [SimpleGraph.isRay_iff] at hr
    have ha_nbr : ∀ {a A₁ u}, a ∈ x.sUnion → ({a, u} : ZFSet.{u}) ∈ g7Edges M x →
        a ∈ A₁ → A₁ ∈ x → u = ZFSet.pair x.sUnion A₁ := by
      intro a A₁ u haU hauE haA₁ hA₁x
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp hauE
      rcases hcond with ⟨A, hAx, a', ha'A, hp⟩ | ⟨_, _, hp⟩
      · rcases upair_eq_iff_ac.mp hp with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩
        · exact (htA_notMem (h1 ▸ haU)).elim
        · have : A = A₁ := by
            by_contra hne
            exact ZFSet.notMem_empty a
              (hdisj A hAx A₁ hA₁x hne ▸ ZFSet.mem_inter.mpr ⟨ha'A, haA₁⟩)
          rw [this]
      · rcases upair_eq_iff_ac.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (ht_notMem (h1 ▸ ZFSet.mem_union.mpr (.inl haU))).elim
        · exact (htA_notMem (h1 ▸ haU)).elim
    have hnot_xU : ∀ n : ℕ, (r (n + 1)).1 ∉ x.sUnion := fun n hn ↦ by
      obtain ⟨A₁, hA₁x, haA₁⟩ := ZFSet.mem_sUnion.mp hn
      have h0 := ha_nbr hn (upair_comm_ac _ _ ▸ (zfSimpleGraph_adj.mp (hr.2 n)).2) haA₁ hA₁x
      have h2 := ha_nbr hn (zfSimpleGraph_adj.mp (hr.2 (n + 1))).2 haA₁ hA₁x
      have : n = n + 2 := hr.1 (Subtype.ext (h0.trans h2.symm))
      omega
    have hhit_t : ∀ n : ℕ, (r (n + 1)).1 = g7Center x ∨ (r (n + 2)).1 = g7Center x := fun n ↦ by
      obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (zfSimpleGraph_adj.mp (hr.2 (n + 1))).2
      rcases hcond with ⟨A, hAx, a, haA, hp⟩ | ⟨_, _, hp⟩
      · rcases upair_eq_iff_ac.mp hp with ⟨_, h⟩ | ⟨h, _⟩
        · exact (hnot_xU (n + 1) (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩)).elim
        · exact (hnot_xU n (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAx, haA⟩)).elim
      · rcases upair_eq_iff_ac.mp hp with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
    rcases hhit_t 0 with h1 | h2
    · have h2ne : (r 2).1 ≠ g7Center x := fun h ↦ by
        have := hr.1 (Subtype.ext (h1.trans h.symm)); omega
      have h3 := (hhit_t 1).resolve_left h2ne
      have : (1 : ℕ) = 3 := hr.1 (Subtype.ext (h1.trans h3.symm)); omega
    · have h3ne : (r 3).1 ≠ g7Center x := fun h ↦ by
        have := hr.1 (Subtype.ext (h2.trans h.symm)); omega
      have h4 := (hhit_t 2).resolve_left h3ne
      have : (2 : ℕ) = 4 := hr.1 (Subtype.ext (h2.trans h4.symm)); omega
  · obtain ⟨M₀, hM₀max⟩ := hasMaximalMatching_iff.mp hMM
    obtain ⟨hM₀M, hM₀E, hM₀matMax⟩ :=
      (isZFMaximalMatching_iff_isMaximalMatchingSet htr hrud hG hEM).mp hM₀max
    obtain ⟨hM₀mat, hM₀cov⟩ := SimpleGraph.isMaximalMatchingSet_iff.mp hM₀matMax
    have huniq_match : ∀ {A a₁ a₂}, ({ZFSet.pair x.sUnion A, a₁} : ZFSet.{u}) ∈ M₀ →
        ({ZFSet.pair x.sUnion A, a₂} : ZFSet.{u}) ∈ M₀ → A ∈ x → a₁ ∈ A → a₂ ∈ A → a₁ = a₂ := by
      intro A a₁ a₂ hm₁ hm₂ hAx ha₁ ha₂
      by_contra hne
      have hs₁ : s(⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩,
          ⟨a₁, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₁⟩)⟩) ∈ toEdgeSym2Set (g7Verts x) M₀ :=
        mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ htA_notMem
          ((show ZFSet.pair x.sUnion A = a₁ from congrArg Subtype.val h) ▸
            ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₁⟩), hm₁⟩
      have hs₂ : s(⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩,
          ⟨a₂, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₂⟩)⟩) ∈ toEdgeSym2Set (g7Verts x) M₀ :=
        mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ htA_notMem
          ((show ZFSet.pair x.sUnion A = a₂ from congrArg Subtype.val h) ▸
            ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₂⟩), hm₂⟩
      have hsne : s((⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩ : ↥(g7Verts x)),
          ⟨a₁, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₁⟩)⟩) ≠
          s(⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩,
            ⟨a₂, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₂⟩)⟩) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hne (congrArg Subtype.val h')
        · exact htA_notMem ((show ZFSet.pair x.sUnion A = a₂ from congrArg Subtype.val h') ▸
            ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₂⟩)
      exact Set.disjoint_left.mp ((SimpleGraph.isMatchingSet_iff _ _).mp hM₀mat |>.2 hs₁ hs₂ hsne)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hex_match : ∀ {A}, A ∈ x → ({g7Center x, ZFSet.pair x.sUnion A} : ZFSet.{u}) ∉ M₀ →
        ∃ a ∈ A, ({ZFSet.pair x.sUnion A, a} : ZFSet.{u}) ∈ M₀ := by
      intro A hAx hnot
      obtain ⟨a₀, ha₀A⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left fun h ↦ h0x (h ▸ hAx)
      have hadj : (zfSimpleGraph (g7Verts x) (g7Edges M x)).Adj
          ⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩
          ⟨a₀, hmemV_a (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₀A⟩)⟩ := zfSimpleGraph_adj.mpr
        ⟨fun h ↦ htA_notMem ((show ZFSet.pair x.sUnion A = a₀ from congrArg Subtype.val h) ▸
          ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₀A⟩), hE1 hAx ha₀A⟩
      rcases hM₀cov hadj with ⟨s, hs, hmem⟩ | ⟨s, hs, hmem⟩
      · obtain ⟨u, v, _, rfl, huv⟩ := mem_toEdgeSym2Set.mp hs
        obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (hM₀E huv)
        have htA_in : ZFSet.pair x.sUnion A ∈ ({u.1, v.1} : ZFSet.{u}) := mem_sym2_val hmem
        rcases hcond with ⟨A', _, a', ha'A', hp⟩ | ⟨A', _, hp⟩
        · have h_in : ZFSet.pair x.sUnion A ∈ ({ZFSet.pair x.sUnion A', a'} : ZFSet.{u}) :=
            hp ▸ htA_in
          rcases ZFSet.mem_insert_iff.mp h_in with h1 | h2
          · obtain rfl := (ZFSet.pair_injective h1).2
            exact ⟨a', ha'A', hp ▸ huv⟩
          · exact (htA_notMem ((ZFSet.mem_singleton.mp h2) ▸
              ZFSet.mem_sUnion.mpr ⟨A', ‹_›, ha'A'⟩)).elim
        · have h_in :
              ZFSet.pair x.sUnion A ∈ ({g7Center x, ZFSet.pair x.sUnion A'} : ZFSet.{u}) :=
            hp ▸ htA_in
          rcases ZFSet.mem_insert_iff.mp h_in with h1 | h2
          · exact (ht_notMem (h1.symm ▸ ZFSet.mem_union.mpr (.inr
              (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hAx⟩)))).elim
          · obtain rfl := (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2
            exact (hnot (hp ▸ huv)).elim
      · obtain ⟨u, v, _, rfl, huv⟩ := mem_toEdgeSym2Set.mp hs
        obtain ⟨_, hcond⟩ := ZFSet.mem_sep.mp (hM₀E huv)
        have ha₀_in : a₀ ∈ ({u.1, v.1} : ZFSet.{u}) := mem_sym2_val hmem
        rcases hcond with ⟨A', hA'x, a', ha'A', hp⟩ | ⟨A', hA'x, hp⟩
        · have h_in : a₀ ∈ ({ZFSet.pair x.sUnion A', a'} : ZFSet.{u}) := hp ▸ ha₀_in
          rcases ZFSet.mem_insert_iff.mp h_in with h1 | h2
          · exact (htA_notMem (h1 ▸ ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₀A⟩)).elim
          · obtain rfl : a₀ = a' := ZFSet.mem_singleton.mp h2
            have hAA' : A = A' := by
              by_contra hne
              exact ZFSet.notMem_empty a₀
                (hdisj A hAx A' hA'x hne ▸ ZFSet.mem_inter.mpr ⟨ha₀A, ha'A'⟩)
            exact ⟨a₀, ha₀A, hAA' ▸ hp ▸ huv⟩
        · have h_in : a₀ ∈ ({g7Center x, ZFSet.pair x.sUnion A'} : ZFSet.{u}) := hp ▸ ha₀_in
          rcases ZFSet.mem_insert_iff.mp h_in with h1 | h2
          · exact (ht_notMem (h1.symm ▸ ZFSet.mem_union.mpr
              (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₀A⟩)))).elim
          · exact (htA_notMem ((ZFSet.mem_singleton.mp h2).symm ▸
              ZFSet.mem_sUnion.mpr ⟨A, hAx, ha₀A⟩)).elim
    by_cases hex0 : ∃ A₀ ∈ x, ({g7Center x, ZFSet.pair x.sUnion A₀} : ZFSet.{u}) ∈ M₀
    · obtain ⟨A₀, hA₀x, hA₀M₀⟩ := hex0
      obtain ⟨r₀, hr₀A₀⟩ := (ZFSet.eq_empty_or_nonempty A₀).resolve_left fun h ↦ h0x (h ▸ hA₀x)
      have hA₀M : A₀ ∈ M := htr.mem_of_mem hxM hA₀x
      have hr₀M : r₀ ∈ M := htr.mem_of_mem hA₀M hr₀A₀
      let R7 : ZFSet.{u} → ZFSet.{u} → Prop := fun A a ↦
        (A = A₀ ∧ a = r₀) ∨ (A ≠ A₀ ∧ ({ZFSet.pair x.sUnion A, a} : ZFSet.{u}) ∈ M₀)
      refine choice_of_existsUnique_def_rel hM hxM (R := R7)
        ((((dtVar 1).eq (dtConst hA₀M)).and ((dtVar 0).eq (dtConst hr₀M))).or <|
          ((dtVar 1).eq (dtConst hA₀M)).not.and
            ((((dtConst hxUM).pair hM (dtVar 1)).upair hM (dtVar 0)).mem (dtConst hM₀M)))
        fun A hAx ↦ ?_
      by_cases hAA₀ : A = A₀
      · subst hAA₀
        exact ⟨r₀, ⟨hr₀A₀, Or.inl ⟨rfl, rfl⟩⟩,
          fun a' ⟨_, hR'⟩ ↦ hR'.elim (·.2) fun ⟨hne, _⟩ ↦ (hne rfl).elim⟩
      · have hnotA : ({g7Center x, ZFSet.pair x.sUnion A} : ZFSet.{u}) ∉ M₀ := fun hAM₀ ↦ by
          have hs₁ : s(⟨g7Center x, ZFSet.mem_insert _ _⟩,
              ⟨ZFSet.pair x.sUnion A₀, hmemV_tA hA₀x⟩) ∈ toEdgeSym2Set (g7Verts x) M₀ :=
            mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ ht_notMem
              ((show g7Center x = ZFSet.pair x.sUnion A₀ from congrArg Subtype.val h) ▸
                ZFSet.mem_union.mpr (.inr (ZFSet.pair_mem_prod.mpr
                  ⟨ZFSet.mem_singleton.mpr rfl, hA₀x⟩))), hA₀M₀⟩
          have hs₂ : s(⟨g7Center x, ZFSet.mem_insert _ _⟩,
              ⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩) ∈ toEdgeSym2Set (g7Verts x) M₀ :=
            mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ ht_notMem
              ((show g7Center x = ZFSet.pair x.sUnion A from congrArg Subtype.val h) ▸
                ZFSet.mem_union.mpr (.inr (ZFSet.pair_mem_prod.mpr
                  ⟨ZFSet.mem_singleton.mpr rfl, hAx⟩))), hAM₀⟩
          have hsne : s((⟨g7Center x, ZFSet.mem_insert _ _⟩ : ↥(g7Verts x)),
              ⟨ZFSet.pair x.sUnion A₀, hmemV_tA hA₀x⟩) ≠
              s(⟨g7Center x, ZFSet.mem_insert _ _⟩, ⟨ZFSet.pair x.sUnion A, hmemV_tA hAx⟩) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hAA₀ (ZFSet.pair_injective (congrArg Subtype.val h')).2.symm
            · exact ht_notMem
                ((show g7Center x = ZFSet.pair x.sUnion A from congrArg Subtype.val h')
                  ▸ ZFSet.mem_union.mpr (.inr (ZFSet.pair_mem_prod.mpr
                    ⟨ZFSet.mem_singleton.mpr rfl, hAx⟩)))
          exact Set.disjoint_left.mp
            ((SimpleGraph.isMatchingSet_iff _ _).mp hM₀mat |>.2 hs₁ hs₂ hsne)
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        obtain ⟨a, haA, haM₀⟩ := hex_match hAx hnotA
        exact ⟨a, ⟨haA, Or.inr ⟨hAA₀, haM₀⟩⟩, fun a' ⟨ha'A, hR'⟩ ↦ hR'.elim
          (fun ⟨heq, _⟩ ↦ (hAA₀ heq).elim)
          fun ⟨_, ha'M₀⟩ ↦ huniq_match ha'M₀ haM₀ hAx ha'A haA⟩
    · refine choice_of_existsUnique_def_rel hM hxM
        (R := fun A a ↦ ({ZFSet.pair x.sUnion A, a} : ZFSet.{u}) ∈ M₀)
        ((((dtConst hxUM).pair hM (dtVar 1)).upair hM (dtVar 0)).mem (dtConst hM₀M))
        fun A hAx ↦ ?_
      obtain ⟨a, haA, haM₀⟩ := hex_match hAx fun h ↦ hex0 ⟨A, hAx, h⟩
      exact ⟨a, ⟨haA, haM₀⟩, fun a' ⟨ha'A, ha'M₀⟩ ↦ huniq_match ha'M₀ haM₀ hAx ha'A haA⟩

/-- **Remark 6.3**: If every connected bipartite graph in `M` has a maximal matching in `M`, then
`M` satisfies the Axiom of Choice. -/
theorem remark_6_3 (hM : M.IsZFModel) (h : SatisfiesConnectedBipartiteMaximalMatching M) :
    M.SatisfiesChoice := by
  rw [satisfiesChoice_iff_forall_disjoint_set hM]; intro x hxM h0x hdisj
  obtain ⟨hVM, hEM, hG, hconn, hbip, _, hchoice⟩ := g7_props hM hxM
  exact hchoice h0x hdisj (h (g7Verts x) hVM (g7Edges M x) hEM hG hconn hbip)

/-- If `M` is a transitive $\mathsf{ZFC}$ model, every set `V ∈ M` is well-orderable in `M`. -/
theorem wellOrderable_of_satisfiesChoice (hM : M.IsZFModel) (hAC : M.SatisfiesChoice)
    {V : ZFSet.{u}} (hVM : V ∈ M) : IsZFWellOrderable M V := by
  obtain ⟨α, hαM, f, hfM, hbij⟩ := (ZFClass.isZFCModel_iff.mpr ⟨hM, hAC⟩).exists_ord_bijection hVM
  exact isZFWellOrderable_iff.mpr ⟨α, hαM, equipotent_iff.mpr ⟨f, hfM, hbij⟩⟩

/-- **Theorem 6.4 (repaired with `Nontrivial ↥V`)**: Over any transitive $\mathsf{ZF}$ model `M`,
$\mathsf{AC}$ is equivalent to items (2), (3), and the repaired nontrivial item (4). -/
theorem theorem_6_4_repaired (hM : M.IsZFModel) : List.TFAE
    [M.SatisfiesChoice,
     SatisfiesConnectedMinimalDominatingSet M,
     SatisfiesConnectedBipartiteMaximalMatching M,
     SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M] := by
  have h12 : M.SatisfiesChoice ↔ SatisfiesConnectedMinimalDominatingSet M :=
    ⟨fun hAC V hVM E hEM hG _ ↦ wellOrderable_hasMinimalDominatingSet hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM), remark_6_1 hM⟩
  have h13 : M.SatisfiesChoice ↔ SatisfiesConnectedBipartiteMaximalMatching M :=
    ⟨fun hAC V hVM E hEM hG _ _ ↦ wellOrderable_hasMaximalMatching hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM), remark_6_3 hM⟩
  have h14 : M.SatisfiesChoice ↔ SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M :=
    ⟨fun hAC V hVM E hEM hG _ hconn _ ↦ wellOrderable_hasMinimalEdgeCover hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM)
      (hasNoIsolatedVertices_of_connected_nontrivial (isZFConnected_iff.mp hconn)),
    remark_6_2_repaired hM⟩
  refine List.tfae_of_forall (b := M.SatisfiesChoice) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm
  · exact h14.symm

/-- **Theorem 6.4 (items 1–3)**: Over any transitive $\mathsf{ZF}$ model `M`, $\mathsf{AC}$ is
equivalent to items (2) and (3) as literally stated. -/
theorem theorem_6_4_one_to_three (hM : M.IsZFModel) : List.TFAE
    [M.SatisfiesChoice,
     SatisfiesConnectedMinimalDominatingSet M,
     SatisfiesConnectedBipartiteMaximalMatching M] :=
  (theorem_6_4_repaired hM).subset (by simp)

/-- **Remark 6.5 (2)**: Over any transitive $\mathsf{ZF}$ model `M`, every connected rayless graph
in `M` has a maximal matching in `M` if and only if `M` satisfies $\mathsf{AC}$. -/
theorem remark_6_5_two (hM : M.IsZFModel) :
    SatisfiesRaylessMaximalMatching M ↔ M.SatisfiesChoice :=
  ⟨fun h ↦ by
    rw [satisfiesChoice_iff_forall_disjoint_set hM]; intro x hxM h0x hdisj
    obtain ⟨hVM, hEM, hG, hconn, _, hray, hchoice⟩ := g7_props hM hxM
    exact hchoice h0x hdisj (h (g7Verts x) hVM (g7Edges M x) hEM hG hconn (hray hdisj)),
   fun hAC V hVM E hEM hG _ _ ↦
    wellOrderable_hasMaximalMatching hM hVM hEM hG (wellOrderable_of_satisfiesChoice hM hAC hVM)⟩

/-- **Remark 6.5** (clauses (1), (2), and repaired (3)): over any transitive $\mathsf{ZF}$ model
`M`, connected rayless minimal dominating sets and nontrivial minimal edge covers imply
$\mathsf{AC}_{\mathrm{fin}}$, while connected rayless maximal matchings are equivalent to
$\mathsf{AC}$. -/
theorem remark_6_5 (hM : M.IsZFModel) :
    (SatisfiesRaylessMinimalDominatingSet M → SatisfiesACFin M) ∧
    (SatisfiesRaylessMaximalMatching M ↔ M.SatisfiesChoice) ∧
    (SatisfiesNontrivialRaylessMinimalEdgeCover M → SatisfiesACFin M) :=
  ⟨remark_6_5_one hM, remark_6_5_two hM, remark_6_5_three_repaired hM⟩

/-! ### 7. Concrete Universe and Von Neumann Stage Witnesses -/

/-- The ambient universe `(Set.univ : ZFClass.{u})` satisfies the Axiom of Choice. -/
theorem satisfiesChoice_univ : ZFClass.SatisfiesChoice (Set.univ : ZFClass.{u}) := by
  rw [ZFClass.satisfiesChoice_iff]; intro x _ h0x; classical
  let pick : ↥x → ZFSet.{u} := fun a ↦
    Classical.choose ((ZFSet.eq_empty_or_nonempty a.1).resolve_left fun h ↦ h0x (h ▸ a.2))
  have hpick : ∀ a : ↥x, pick a ∈ a.1 := fun a ↦
    Classical.choose_spec ((ZFSet.eq_empty_or_nonempty a.1).resolve_left fun h ↦ h0x (h ▸ a.2))
  let c : ZFSet.{u} := (x.prod x.sUnion).sep fun p ↦ ∃ a : ↥x, p = ZFSet.pair a.1 (pick a)
  refine ⟨c, Set.mem_univ c, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a _ y hy ↦ ?_⟩
  · refine ⟨pick ⟨a, ha⟩, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨ha, ZFSet.mem_sUnion.mpr ⟨a, ha, hpick ⟨a, ha⟩⟩⟩, ⟨a, ha⟩, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, a', hp⟩ := ZFSet.mem_sep.mp hy; obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hp
    exact congrArg pick (Subtype.ext h1.symm)
  · obtain ⟨_, a', hp⟩ := ZFSet.mem_sep.mp hy; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact hpick a'

/-- Concrete positive model witness: `(Set.univ : ZFClass.{u})` is a transitive $\mathsf{ZF}$ model
satisfying $\mathsf{AC}$, $\mathsf{AC}_{\mathrm{fin}}$, $\mathsf{AC}_2$, and the connected graph
covering and matching principles on nontrivial vertex sets. -/
theorem exists_isZFModel_satisfiesChoice_and_covering_principles :
    ∃ M : ZFClass.{u}, M.IsZFModel ∧ M.SatisfiesChoice ∧ SatisfiesACFin M ∧ SatisfiesAC2 M ∧
      SatisfiesConnectedMinimalDominatingSet M ∧ SatisfiesConnectedBipartiteMaximalMatching M ∧
      SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover M ∧
      SatisfiesRaylessMinimalDominatingSet M ∧ SatisfiesRaylessMaximalMatching M ∧
      SatisfiesNontrivialRaylessMinimalEdgeCover M := by
  have hM : ZFClass.IsZFModel (Set.univ : ZFClass.{u}) := ZFClass.isZFModel_univ
  have hAC : ZFClass.SatisfiesChoice (Set.univ : ZFClass.{u}) := satisfiesChoice_univ
  refine ⟨Set.univ, hM, hAC,
    satisfiesACFin_iff.mpr (fun x hx h0x _ ↦
      satisfiesChoice_iff_forall_hasChoiceFunc.mp hAC x hx h0x),
    satisfiesAC2_iff.mpr (fun x hx hpair ↦
      satisfiesChoice_iff_forall_hasChoiceFunc.mp hAC x hx fun h0 ↦
        let ⟨u, _, _, heq⟩ := hpair ∅ h0
        ZFSet.notMem_empty u (heq ▸ ZFSet.mem_insert _ _)),
    fun V hVM E hEM hG _ ↦ wellOrderable_hasMinimalDominatingSet hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM),
    fun V hVM E hEM hG _ _ ↦ wellOrderable_hasMaximalMatching hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM),
    fun V hVM E hEM hG _ hconn _ ↦ wellOrderable_hasMinimalEdgeCover hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM)
      (hasNoIsolatedVertices_of_connected_nontrivial (isZFConnected_iff.mp hconn)),
    fun V hVM E hEM hG _ _ ↦ wellOrderable_hasMinimalDominatingSet hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM),
    (remark_6_5_two hM).mpr hAC,
    fun V hVM E hEM hG _ hconn _ ↦ wellOrderable_hasMinimalEdgeCover hM hVM hEM hG
      (wellOrderable_of_satisfiesChoice hM hAC hVM)
      (hasNoIsolatedVertices_of_connected_nontrivial (isZFConnected_iff.mp hconn))⟩

attribute [nolint defsWithUnderscore]
  SatisfiesConnectedMinimalDominatingSet SatisfiesConnectedBipartiteMaximalMatching
  SatisfiesConnectedBipartiteMinimalEdgeCover SatisfiesNontrivialConnectedBipartiteMinimalEdgeCover
  SatisfiesRaylessMinimalDominatingSet SatisfiesRaylessMaximalMatching
  SatisfiesRaylessMinimalEdgeCover SatisfiesNontrivialRaylessMinimalEdgeCover k1Verts k1Edges

end Papers.arxiv_2309_06116

