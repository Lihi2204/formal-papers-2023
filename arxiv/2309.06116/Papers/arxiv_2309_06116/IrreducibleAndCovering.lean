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
public import Papers.arxiv_2309_06116.IrreducibleAndCoveringGraphs
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Section 5: Irreducible Proper Coloring and Covering Properties

Formalization of Section 5 (Theorem 5.1, Claims 5.2 and 5.3, the $G_4$ $|A_i| = 1$ erratum
counterexample, the sharp $2 \le |A_i|$ uniqueness lemma, and the unconditional $(5) \Rightarrow
(1)$ implication) of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing
colorings, proper colorings, and covering properties without the Axiom of Choice"*
(`arXiv:2309.06116`), proved inside an arbitrary transitive $\mathsf{ZF}$ model under standard
Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U fam famB i : ZFSet.{u}}

/-! ### 1. Section 5 Graph-Property Principles and `(1) ⇒ (2)–(5)` -/

/-- Every infinite locally finite connected graph in `M` has an irreducible proper coloring in
`M`. -/
def SatisfiesILFCIrreducibleProperColoring (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasIrreducibleProperColoring M V E

theorem satisfiesILFCIrreducibleProperColoring_def (M) :
    SatisfiesILFCIrreducibleProperColoring M =
      (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasIrreducibleProperColoring M V E) := by rfl

@[grind =] theorem satisfiesILFCIrreducibleProperColoring_iff :
    SatisfiesILFCIrreducibleProperColoring M ↔
      ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasIrreducibleProperColoring M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a minimal dominating set in `M`. -/
def SatisfiesILFCMinimalDominatingSet (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasMinimalDominatingSet M V E

theorem satisfiesILFCMinimalDominatingSet_def (M) :
    SatisfiesILFCMinimalDominatingSet M =
      (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMinimalDominatingSet M V E) := by rfl

@[grind =] theorem satisfiesILFCMinimalDominatingSet_iff :
    SatisfiesILFCMinimalDominatingSet M ↔
      ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMinimalDominatingSet M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a minimal edge cover in `M`. -/
def SatisfiesILFCMinimalEdgeCover (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasMinimalEdgeCover M V E

theorem satisfiesILFCMinimalEdgeCover_def (M) :
    SatisfiesILFCMinimalEdgeCover M =
      (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMinimalEdgeCover M V E) := by rfl

@[grind =] theorem satisfiesILFCMinimalEdgeCover_iff :
    SatisfiesILFCMinimalEdgeCover M ↔
      ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMinimalEdgeCover M V E := by rfl

/-- Every infinite locally finite connected graph in `M` has a maximal matching in `M`. -/
def SatisfiesILFCMaximalMatching (M : ZFClass.{u}) : Prop :=
  ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
    IsZFConnected V E → HasMaximalMatching M V E

theorem satisfiesILFCMaximalMatching_def (M) :
    SatisfiesILFCMaximalMatching M =
      (∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMaximalMatching M V E) := by rfl

@[grind =] theorem satisfiesILFCMaximalMatching_iff :
    SatisfiesILFCMaximalMatching M ↔
      ∀ V ∈ M, ∀ E ∈ M, IsZFGraph V E → IsZFInfinite V → IsZFLocallyFinite V E →
        IsZFConnected V E → HasMaximalMatching M V E := by rfl

/-- **Theorem 5.1, `(1) ⇒ (2)`**: König's lemma in `M` implies every infinite locally finite
connected graph in `M` has an irreducible proper coloring in `M`. -/
theorem satisfiesILFCIrreducibleProperColoring_of_konig (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCIrreducibleProperColoring M := by
  have hac := (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk
  intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasIrreducibleProperColoring hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
      hM hac hVM hEM hG hinf hlf hconn).2

/-- **Theorem 5.1, `(1) ⇒ (3)`**: König's lemma in `M` implies every infinite locally finite
connected graph in `M` has a minimal dominating set in `M`. -/
theorem satisfiesILFCMinimalDominatingSet_of_konig (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCMinimalDominatingSet M := by
  have hac := (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk
  intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasMinimalDominatingSet hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
      hM hac hVM hEM hG hinf hlf hconn).2

/-- **Theorem 5.1, `(1) ⇒ (4)`**: König's lemma in `M` implies every infinite locally finite
connected graph in `M` has a minimal edge cover in `M`. -/
theorem satisfiesILFCMinimalEdgeCover_of_konig (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCMinimalEdgeCover M := by
  have hac := (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk
  intro V hVM E hEM hG hinf hlf hconn
  have _ : Infinite ↥V := isZFInfinite_iff.mp hinf
  exact wellOrderable_hasMinimalEdgeCover hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
      hM hac hVM hEM hG hinf hlf hconn).2
    (hasNoIsolatedVertices_of_connected_nontrivial (isZFConnected_iff.mp hconn))

/-- **Theorem 5.1, `(1) ⇒ (5)`**: König's lemma in `M` implies every infinite locally finite
connected graph in `M` has a maximal matching in `M`. -/
theorem satisfiesILFCMaximalMatching_of_konig (hM : M.IsZFModel)
    (hk : SatisfiesKonigRayChoice M) : SatisfiesILFCMaximalMatching M := by
  have hac := (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mp hk
  intro V hVM E hEM hG hinf hlf hconn
  exact wellOrderable_hasMaximalMatching hM hVM hEM hG
    (infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable
      hM hac hVM hEM hG hinf hlf hconn).2

/-! ### 2. Internal Definability, `ℕ`-Omega, and Choice Helpers -/

private lemma vecCons_succ_ic {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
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
    simp only [Matrix.cons_val_zero, vecCons_succ_ic]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsDT.mem {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ_ic]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsDT.pair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ic]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.upair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ic]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.singleton (hM : M.IsZFModel) {k : ℕ} {t : (Fin k → M) → ZFSet.{u}}
    (ht : IsDT M k t) : IsDT M k (fun xs ↦ ({t xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.singleton_mem (ht.1 xs),
    (ht.upair hM ht).2.congr fun xs ↦ by simp⟩

private lemma IsDT.ball (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((dtVar 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ic]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma IsDT.bex (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((dtVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ic]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma sep_mem_isDef_ic (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private lemma sep_graph_mem_isDef_ic (hM : M.IsZFModel) {A B : ZFSet.{u}} (hAM : A ∈ M)
    (hBM : B ∈ M) {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ZFClass.IsDef M 2 (fun xs ↦ R (xs 1).1 (xs 0).1)) :
    (A.prod B).sep (fun p ↦ ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b ∧ R a b) ∈ M :=
  sep_mem_isDef_ic hM (hM.isRudimentaryClosed.prod_mem hAM hBM) <|
    (dtConst hAM).bex hM.isTransitiveClass <| (dtConst hBM).bex hM.isTransitiveClass <|
      ((dtVar 2).eq ((dtVar 1).pair hM (dtVar 0))).and ((hR.relabel ![0, 1]).congr fun _ ↦ .rfl)

private lemma partial_choice_of_existsUnique_def_rel_ic (hM : M.IsZFModel)
    {J fam : ZFSet.{u}} (hJM : J ∈ M) (hfamM : fam ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : ZFClass.IsDef M 2 (fun xs ↦ R (xs 1).1 (xs 0).1))
    (huniq : ∀ i ∈ J, ∃! x, x ∈ (zfRange fam).sUnion ∧ R i x)
    (hmem : ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → R i y → y ∈ A) :
    ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
      ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A := by
  let U' := (zfRange fam).sUnion
  have hU'M : U' ∈ M := hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM)
  let g := (J.prod U').sep (fun p ↦ ∃ i ∈ J, ∃ x ∈ U', p = ZFSet.pair i x ∧ R i x)
  have hgM : g ∈ M := sep_graph_mem_isDef_ic hM hJM hU'M hR
  have hiff : ∀ {i x}, i ∈ J → x ∈ U' → (ZFSet.pair i x ∈ g ↔ R i x) := fun {i x} hi hx ↦
    ZFSet.mem_sep.trans ⟨fun ⟨_, _, _, _, _, hp, h⟩ ↦
        let ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; h,
      fun h ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hi, hx⟩, i, hi, x, hx, rfl, h⟩⟩
  refine ⟨g, hgM, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun i hi ↦ ?_⟩, fun i hi A y hiA hiy ↦ ?_⟩
  · obtain ⟨x, hx, hxU⟩ := huniq i hi
    refine ⟨x, (hiff hi hx.1).mpr hx.2, fun x' hx' ↦ ?_⟩
    obtain ⟨_, _, _, y, hy, hp, hyR⟩ := ZFSet.mem_sep.mp hx'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact hxU _ ⟨hy, hyR⟩
  · obtain ⟨_, _, _, z, _, hp, hzR⟩ := ZFSet.mem_sep.mp hiy
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    exact hmem i hi A y hiA hzR

private noncomputable def natZF_ic (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private lemma natZF_ic_injective : Function.Injective natZF_ic.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma natZF_ic_mem_omega (n : ℕ) : natZF_ic.{u} n ∈ ZFSet.omega.{u} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, natZF_ic, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private lemma mem_omega_iff_natZF_ic {z : ZFSet.{u}} :
    z ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, z = natZF_ic n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨_, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

private lemma empty_eq_natZF_ic_zero : (∅ : ZFSet.{u}) = natZF_ic.{u} 0 := by simp [natZF_ic]

private lemma insert_natZF_ic (n : ℕ) :
    insert (natZF_ic.{u} n) (natZF_ic n) = natZF_ic (n + 1) := by
  simp [natZF_ic, Nat.cast_add, Nat.cast_one]

private lemma upair_comm_ic (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]

private lemma upair_eq_iff_ic {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm_ic _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp

private lemma mem_sym2_val_ic {V : ZFSet.{u}} {a b w : ↥V} (h : w ∈ s(a, b)) :
    w.1 ∈ ({a.1, b.1} : ZFSet.{u}) :=
  (Sym2.mem_iff.mp h).elim
    (fun h' ↦ by rw [congrArg Subtype.val h']; exact ZFSet.mem_insert _ _)
    (fun h' ↦ by
      rw [congrArg Subtype.val h']; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private lemma unique_index_of_disjoint_ic {fam : ZFSet.{u}}
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    {i j A B x : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hj : j ∈ ZFSet.omega)
    (hiA : ZFSet.pair i A ∈ fam) (hjB : ZFSet.pair j B ∈ fam) (hxA : x ∈ A) (hxB : x ∈ B) :
    i = j := by
  by_contra hne
  exact ZFSet.notMem_empty x (hdisj i hi j hj hne A B hiA hjB ▸ ZFSet.mem_inter.mpr ⟨hxA, hxB⟩)

/-! ### 3. Claim 5.2 and `(2) ⇒ (1)` via $G_2$ -/

/-- **Claim 5.2**: For any disjoint countable family `fam` of nonempty finite sets in `M` without
a partial choice function in `M`, the graph $G_2$ has no irreducible proper vertex coloring in
`M`. -/
theorem g2_not_hasIrreducibleProperColoring (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅)
    (hfin : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → Finite ↥A)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    (hnoPCF : ¬ ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
      ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
        ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A) :
    ¬ HasIrreducibleProperColoring M (g2Verts fam) (g2Edges M fam) := by
  rintro hIrred
  obtain ⟨C, f, hCI⟩ := hasIrreducibleProperColoring_iff.mp hIrred
  obtain ⟨hP, hpair⟩ := isZFIrreducibleColoring_iff.mp hCI
  obtain ⟨hCM, hfM, hf, hprop⟩ := isZFProperVertexColoring_iff.mp hP
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  let Jc (c : ZFSet.{u}) : ZFSet.{u} := ZFSet.omega.sep fun n ↦
    ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, ZFSet.pair x c ∈ f
  have hJc_fin : ∀ c ∈ C, Finite ↥(Jc c) := fun c hcC ↦ by
    have hcM := htr.mem_of_mem hCM hcC
    have hJcM : Jc c ∈ M := sep_mem_isDef_ic hM hrud.omega_mem <|
      (dtConst hrfM).bex htr <| (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
        (dtVar 0).bex htr <| (((dtVar 0).pair hM (dtConst hcM)).mem (dtConst hfM))
    by_contra hnotfin
    have hJcInf : Infinite ↥(Jc c) := not_finite_iff_infinite.mp hnotfin
    let Rc : ZFSet.{u} → ZFSet.{u} → Prop := fun n x ↦
      ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧ x ∈ A ∧ ZFSet.pair x c ∈ f
    have hRc : ZFClass.IsDef M 2 (fun xs ↦ Rc (xs 1).1 (xs 0).1) :=
      (dtConst hrfM).bex htr <| (((dtVar 2).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
        ((dtVar 1).mem (dtVar 0)).and (((dtVar 1).pair hM (dtConst hcM)).mem (dtConst hfM))
    obtain ⟨g, hgM, hg, hgmem⟩ := partial_choice_of_existsUnique_def_rel_ic hM hJcM hfamM hRc
      (fun n hnJ ↦ by
        obtain ⟨hnω, A, hAR, hnA, x, hxA, hxc⟩ := ZFSet.mem_sep.mp hnJ
        refine ⟨x, ⟨ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩, A, hAR, hnA, hxA, hxc⟩,
          fun y ⟨_, A', _, hnA', hyA', hyc⟩ ↦ ?_⟩
        rw [show A' = A from (hfam.2 n hnω).unique hnA' hnA] at hyA'
        by_contra hxy
        exact hprop y (mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hyA'⟩)))
          x (mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩)))
          (g2_mem_edges_within hM hfamM hnω hnA hyA' hxA hxy) c hyc hxc)
      (fun n hnJ A y hnA ⟨_, _, hnA', hyA', _⟩ ↦
        (hfam.2 n (ZFSet.sep_subset hnJ)).unique hnA' hnA ▸ hyA')
    exact hnoPCF ⟨Jc c, hJcM, ZFSet.sep_subset, hJcInf, g, hgM, hg, hgmem⟩
  obtain ⟨A₀, h0A₀, _⟩ := hfam.2 (natZF_ic 0) (natZF_ic_mem_omega 0)
  obtain ⟨x₀, hx₀A₀⟩ := (ZFSet.eq_empty_or_nonempty A₀).resolve_left
    (hne _ (natZF_ic_mem_omega 0) A₀ h0A₀)
  have hx₀V : x₀ ∈ g2Verts fam :=
    mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A₀, mem_zfRange.mpr ⟨_, h0A₀⟩, hx₀A₀⟩))
  obtain ⟨c₀, hc₀f, _⟩ := hf.2 x₀ hx₀V
  have hc₀C : c₀ ∈ C := (ZFSet.pair_mem_prod.mp (hf.1 hc₀f)).2
  obtain ⟨ct, hctf, _⟩ := hf.2 (g2Root fam) (mem_g2Verts.mpr (.inl rfl))
  have hctC : ct ∈ C := (ZFSet.pair_mem_prod.mp (hf.1 hctf)).2
  have hJc_nat_fin : ∀ c ∈ C, ({m : ℕ | natZF_ic.{u} m ∈ Jc c}).Finite := fun c hcC ↦ by
    have _ : Finite ↥(Jc c) := hJc_fin c hcC
    have _ : Finite {m : ℕ | natZF_ic.{u} m ∈ Jc c} :=
      Finite.of_injective (fun m : {m : ℕ | natZF_ic.{u} m ∈ Jc c} ↦ (⟨natZF_ic m.1, m.2⟩ :
          ↥(Jc c))) fun _ _ h ↦ Subtype.ext (natZF_ic_injective (congrArg Subtype.val h))
    exact Set.toFinite _
  let Idx₀ : Set ℕ := {m : ℕ | natZF_ic.{u} m ∈ Jc c₀}
  have hIdx₀_fin : Idx₀.Finite := hJc_nat_fin c₀ hc₀C
  let N : ℕ := hIdx₀_fin.toFinset.sup id + 2
  let famVal (k : ℕ) : ZFSet.{u} :=
    Classical.choose (hfam.2 (natZF_ic k) (natZF_ic_mem_omega k))
  have hfamVal : ∀ k : ℕ, ZFSet.pair (natZF_ic k) (famVal k) ∈ fam :=
    fun k ↦ (Classical.choose_spec (hfam.2 (natZF_ic k) (natZF_ic_mem_omega k))).1
  have hmemV : ∀ k x, x ∈ famVal k → x ∈ g2Verts fam := fun k x hx ↦
    mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨famVal k, mem_zfRange.mpr ⟨_, hfamVal k⟩, hx⟩))
  let BadColors : Set ZFSet.{u} := insert c₀ (insert ct (Set.range fun p : (k : Fin N) ×
      ↥(famVal k.1) ↦ (zfFuncToMap hf ⟨p.2.1, hmemV p.1.1 p.2.1 p.2.2⟩).1))
  have _ : ∀ k : Fin N, Finite ↥(famVal k.1) :=
    fun k ↦ hfin _ (natZF_ic_mem_omega k.1) _ (hfamVal k.1)
  have hBad_fin : BadColors.Finite := ((Set.finite_range _).insert ct).insert c₀
  have hex_c₁ : ∃ c₁ ∈ C, c₁ ∉ BadColors := by
    by_contra! hall
    let Fc : ZFSet.{u} → Set ℕ := fun c ↦ {m : ℕ | c ∈ C ∧ natZF_ic.{u} m ∈ Jc c}
    have hFc_fin : ∀ c ∈ BadColors, (Fc c).Finite := fun c _ ↦ by
      by_cases hc : c ∈ C
      · simpa only [Fc, hc, true_and] using hJc_nat_fin c hc
      · simp [Fc, hc]
    have hU_fin : (⋃ c ∈ BadColors, Fc c).Finite := hBad_fin.biUnion hFc_fin
    have hsub : (Set.univ : Set ℕ) ⊆ ⋃ c ∈ BadColors, Fc c := fun k _ ↦ by
      obtain ⟨xk, hxk⟩ := (ZFSet.eq_empty_or_nonempty (famVal k)).resolve_left
        (hne _ (natZF_ic_mem_omega k) _ (hfamVal k))
      let vx : ↥(g2Verts fam) := ⟨xk, hmemV k xk hxk⟩
      let ck := (zfFuncToMap hf vx).1
      have hckC : ck ∈ C := (zfFuncToMap hf vx).2
      exact Set.mem_iUnion₂.mpr ⟨ck, hall ck hckC, hckC, ZFSet.mem_sep.mpr ⟨natZF_ic_mem_omega k,
        famVal k, mem_zfRange.mpr ⟨_, hfamVal k⟩, hfamVal k, xk, hxk, pair_zfFuncToMap_mem hf vx⟩⟩
    exact Set.infinite_univ (hU_fin.subset hsub)
  obtain ⟨c₁, hc₁C, hc₁Bad⟩ := hex_c₁
  have hc₁ne : c₁ ≠ c₀ := fun h ↦ hc₁Bad (h ▸ Set.mem_insert c₀ _)
  have hc₁ct : c₁ ≠ ct :=
    fun h ↦ hc₁Bad (by rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨u, huV, v, hvV, huvE, huCol, hvCol⟩ := hpair c₀ hc₀C c₁ hc₁C hc₁ne.symm
  have hcol_pair : ∃ a ∈ g2Verts fam, ∃ b ∈ g2Verts fam, ({a, b} : ZFSet.{u}) ∈ g2Edges M fam ∧
      ZFSet.pair a c₀ ∈ f ∧ ZFSet.pair b c₁ ∈ f := by
    rcases huCol with hu0 | hu1 <;> rcases hvCol with hv0 | hv1
    · exact (hprop u huV v hvV huvE c₀ hu0 hv0).elim
    · exact ⟨u, huV, v, hvV, huvE, hu0, hv1⟩
    · exact ⟨v, hvV, u, huV, upair_comm_ic u v ▸ huvE, hv0, hu1⟩
    · exact (hprop u huV v hvV huvE c₁ hu1 hv1).elim
  obtain ⟨a, haV, b, hbV, habE, hac₀, hbc₁⟩ := hcol_pair
  have hNotN : ∀ (k : ℕ) (hk : k < N), b ∉ famVal k := fun k hk hbk ↦ hc₁Bad <|
    Set.mem_insert_of_mem _ <| Set.mem_insert_of_mem _ ⟨⟨⟨k, hk⟩, ⟨b, hbk⟩⟩, by
      dsimp only
      exact congrArg Subtype.val ((zfFuncToMap_eq_iff hf ⟨b, hbV⟩ ⟨c₁, hc₁C⟩).mpr hbc₁)⟩
  rcases mem_g2Verts.mp haV with rfl | haU
  · rcases (mem_g2Edges.mp habE).2 with
        ⟨_, _, A, hAR, _, x, hx, _, _, _, hp⟩ |
        ⟨_, _, A, hAR, B, hBR, _, _, x, hx, y, hy, hp⟩ |
        ⟨A, _, h0A, x, hx, hp⟩
    · rcases upair_eq_iff_ic.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact g2Root_notMem_sUnion fam (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, ‹_›⟩)
    · rcases upair_eq_iff_ic.mp hp with ⟨h, _⟩ | ⟨h, _⟩
      · exact g2Root_notMem_sUnion fam (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩)
      · exact g2Root_notMem_sUnion fam (h ▸ ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩)
    · rcases upair_eq_iff_ic.mp hp with ⟨_, rfl⟩ | ⟨h, _⟩
      · have hA0 : A = famVal 0 := (hfam.2 (natZF_ic 0) (natZF_ic_mem_omega 0)).unique
          (empty_eq_natZF_ic_zero ▸ h0A) (hfamVal 0)
        exact hNotN 0 (by omega) (hA0 ▸ hx)
      · exact g2Root_notMem_sUnion fam
          (h ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨∅, h0A⟩, hx⟩)
  · obtain ⟨A, hAR, haA⟩ := ZFSet.mem_sUnion.mp haU
    obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF_ic.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
    have hmIdx : m ∈ Idx₀ := show natZF_ic.{u} m ∈ Jc c₀ from
      ZFSet.mem_sep.mpr ⟨natZF_ic_mem_omega m, A, hAR, hnA, a, haA, hac₀⟩
    have hm_le : m ≤ hIdx₀_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hIdx₀_fin.mem_toFinset.mpr hmIdx)
    rcases mem_g2Verts.mp hbV with rfl | hbU
    · exact hc₁ct ((hf.2 (g2Root fam) (mem_g2Verts.mpr (.inl rfl))).unique hbc₁ hctf)
    · obtain ⟨B, hBR, hbB⟩ := ZFSet.mem_sUnion.mp hbU
      obtain ⟨l, hlB⟩ := mem_zfRange.mp hBR
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ic.mp (ZFSet.pair_mem_prod.mp (hfam.1 hlB)).1
      have hBk : B = famVal k :=
        (hfam.2 (natZF_ic k) (natZF_ic_mem_omega k)).unique hlB (hfamVal k)
      rcases g2_adj_cases hdisj habE hnA hlB haA hbB with rfl | rfl | rfl
      · exact hNotN m (by omega) (hBk ▸ hbB)
      · exact hNotN (m + 1) (by omega) (hBk ▸ hbB)
      · exact hNotN k (by omega) (hBk ▸ hbB)

/-- **Theorem 5.1, `(2) ⇒ (1)`**: If every infinite locally finite connected graph in `M` has an
irreducible proper coloring in `M`, then König's infinity lemma holds in `M`. -/
theorem konig_of_satisfiesILFCIrreducibleProperColoring (hM : M.IsZFModel)
    (h2 : SatisfiesILFCIrreducibleProperColoring M) : SatisfiesKonigRayChoice M := by
  rw [satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM,
    satisfiesCountableACFin_iff_satisfiesPartialCountableACFin hM,
    satisfiesPartialCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin hdisj
  by_contra hnoPCF
  obtain ⟨hVM, hEM, hG, hinf, hlf, hconn⟩ := g2_props hM hfamM hfam hne hfin hdisj
  exact g2_not_hasIrreducibleProperColoring hM hfamM hfam hne hfin hdisj hnoPCF
    (h2 (g2Verts fam) hVM (g2Edges M fam) hEM hG hinf hlf hconn)

/-! ### 4. Minimal Dominating Sets and `(3) ⇒ (1)` via $G_2^1$ -/

/-- For any disjoint countable family `fam` of nonempty finite sets in `M` without a partial
choice function in `M`, the graph $G_2^1$ has no minimal dominating set in `M`. -/
theorem g21_not_hasMinimalDominatingSet (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅)
    (_hfin : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → Finite ↥A)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    (hnoPCF : ¬ ∃ J ∈ M, J ⊆ ZFSet.omega ∧ Infinite ↥J ∧
      ∃ g ∈ M, ZFSet.IsFunc J (zfRange fam).sUnion g ∧
        ∀ i ∈ J, ∀ A y, ZFSet.pair i A ∈ fam → ZFSet.pair i y ∈ g → y ∈ A) :
    ¬ HasMinimalDominatingSet M (g21Verts fam) (g21Edges M fam) := by
  rintro hDom
  obtain ⟨D, hDmin⟩ := hasMinimalDominatingSet_iff.mp hDom
  obtain ⟨hDdom, hmin⟩ := isZFMinimalDominatingSet_iff.mp hDmin
  obtain ⟨hDM, hDV, hdom⟩ := isZFDominatingSet_iff.mp hDdom
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  let J : ZFSet.{u} := ZFSet.omega.sep fun n ↦
    ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧ ∃ x ∈ A, x ∈ D
  have hJM : J ∈ M := sep_mem_isDef_ic hM hrud.omega_mem <|
    (dtConst hrfM).bex htr <| (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 0).mem (dtConst hDM)
  have hJ_unbounded : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ natZF_ic.{u} m ∈ J := fun N ↦ by
    obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ic (N + 1)) (natZF_ic_mem_omega (N + 1))
    obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left
      (hne _ (natZF_ic_mem_omega (N + 1)) A hkA)
    have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨_, hkA⟩
    have hxV : x ∈ g21Verts fam := mem_g21Verts.mpr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩)
    by_cases hxD : x ∈ D
    · exact ⟨N + 1, Nat.le_succ N, ZFSet.mem_sep.mpr
        ⟨natZF_ic_mem_omega (N + 1), A, hAR, hkA, x, hxA, hxD⟩⟩
    · obtain ⟨y, hyD, hadj⟩ :=
        (SimpleGraph.isDominatingSet_iff _ _).mp hdom ⟨x, hxV⟩ (by simpa using hxD)
      obtain ⟨B, hBR, hyB⟩ := ZFSet.mem_sUnion.mp (mem_g21Verts.mp y.2)
      obtain ⟨l, hlB⟩ := mem_zfRange.mp hBR
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF_ic.mp (ZFSet.pair_mem_prod.mp (hfam.1 hlB)).1
      rcases g21_adj_cases hdisj (zfSimpleGraph_adj.mp hadj).2 hkA hlB hxA hyB with
          rfl | rfl | hm1
      · exact ⟨N + 1, Nat.le_succ N, ZFSet.mem_sep.mpr
          ⟨natZF_ic_mem_omega (N + 1), B, hBR, hlB, y.1, hyB, mem_toVertexSubset.mp hyD⟩⟩
      · exact ⟨N + 2, by omega, ZFSet.mem_sep.mpr
          ⟨natZF_ic_mem_omega (N + 2), B, hBR, hlB, y.1, hyB, mem_toVertexSubset.mp hyD⟩⟩
      · exact ⟨m, by omega, ZFSet.mem_sep.mpr
          ⟨natZF_ic_mem_omega m, B, hBR, hlB, y.1, hyB, mem_toVertexSubset.mp hyD⟩⟩
  have hJInf : Infinite ↥J := by
    by_contra hnot
    have _ : Finite ↥J := not_infinite_iff_finite.mp hnot
    let Idx : Set ℕ := {m : ℕ | natZF_ic.{u} m ∈ J}
    have _ : Finite Idx := Finite.of_injective
      (fun m : Idx ↦ (⟨natZF_ic m.1, m.2⟩ : ↥J))
      fun _ _ h ↦ Subtype.ext (natZF_ic_injective (congrArg Subtype.val h))
    have hIdx_fin : Idx.Finite := Set.toFinite _
    obtain ⟨m, hmle, hmJ⟩ := hJ_unbounded (hIdx_fin.toFinset.sup id + 1)
    have hm_sup : m ≤ hIdx_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hIdx_fin.mem_toFinset.mpr hmJ)
    omega
  have huniq_D : ∀ {n A x y : ZFSet.{u}}, n ∈ ZFSet.omega → ZFSet.pair n A ∈ fam →
      x ∈ A → y ∈ A → x ∈ D → y ∈ D → x = y := by
    intro n A x y hnω hnA hxA hyA hxD hyD
    by_contra hxy
    let D' := D \ {x}
    have hD'M : D' ∈ M := hrud.sdiff_mem hDM (hrud.singleton_mem (htr.mem_of_mem hDM hxD))
    have hD'V : D' ⊆ g21Verts fam := fun z hz ↦ hDV (ZFSet.mem_sdiff.mp hz).1
    have hyD' : y ∈ D' := ZFSet.mem_sdiff.mpr ⟨hyD, fun h ↦ hxy (ZFSet.mem_singleton.mp h).symm⟩
    have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
    have hyV : y ∈ g21Verts fam := mem_g21Verts.mpr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hyA⟩)
    have hdom' : (zfSimpleGraph (g21Verts fam) (g21Edges M fam)).IsDominatingSet
        (toVertexSubset (g21Verts fam) D') := by
      rw [SimpleGraph.isDominatingSet_iff]; intro u huD'
      have huD'_mem : u.1 ∉ D' := fun h ↦ huD' (mem_toVertexSubset.mpr h)
      by_cases hux : u.1 = x
      · refine ⟨⟨y, hyV⟩, mem_toVertexSubset.mpr hyD', zfSimpleGraph_adj.mpr
            ⟨fun h ↦ hxy (hux.symm.trans (congrArg Subtype.val h)), ?_⟩⟩
        rw [hux]; exact g21_mem_edges_within hM hfamM hnω hnA hxA hyA hxy
      · have huD : u.1 ∉ D := fun h ↦ huD'_mem (ZFSet.mem_sdiff.mpr
          ⟨h, fun h' ↦ hux (ZFSet.mem_singleton.mp h')⟩)
        obtain ⟨v, hvD, hadj⟩ :=
          (SimpleGraph.isDominatingSet_iff _ _).mp hdom u (by simpa using huD)
        by_cases hvx : v.1 = x
        · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ic.mp hnω
          obtain ⟨B, hBR, huB⟩ := ZFSet.mem_sUnion.mp (mem_g21Verts.mp u.2)
          obtain ⟨l, hlB⟩ := mem_zfRange.mp hBR
          obtain ⟨m, rfl⟩ := mem_omega_iff_natZF_ic.mp (ZFSet.pair_mem_prod.mp (hfam.1 hlB)).1
          have huvE : ({u.1, x} : ZFSet.{u}) ∈ g21Edges M fam :=
            hvx ▸ (zfSimpleGraph_adj.mp hadj).2
          rcases g21_adj_cases hdisj huvE hlB hnA huB hxA with rfl | rfl | rfl
          · have hBA : B = A := (hfam.2 (natZF_ic m) (natZF_ic_mem_omega m)).unique hlB hnA
            have huy : u.1 ≠ y := fun h ↦ huD'_mem (h ▸ hyD')
            exact ⟨⟨y, hyV⟩, mem_toVertexSubset.mpr hyD', zfSimpleGraph_adj.mpr
              ⟨fun h ↦ huy (congrArg Subtype.val h),
                g21_mem_edges_within hM hfamM hnω hnA (hBA ▸ huB) hyA huy⟩⟩
          · have huy : u.1 ≠ y := fun h ↦ ZFSet.notMem_empty y (hdisj (natZF_ic m)
              (natZF_ic_mem_omega m) (natZF_ic (m + 1)) (natZF_ic_mem_omega (m + 1))
              (fun heq ↦ by have := natZF_ic_injective heq; omega) B A hlB hnA ▸
              ZFSet.mem_inter.mpr ⟨h ▸ huB, hyA⟩)
            exact ⟨⟨y, hyV⟩, mem_toVertexSubset.mpr hyD', zfSimpleGraph_adj.mpr
              ⟨fun h ↦ huy (congrArg Subtype.val h),
                g21_mem_edges_step hM hfamM (natZF_ic_mem_omega m) hlB
                  ((insert_natZF_ic m).symm ▸ hnA) huB hyA⟩⟩
          · have huy : u.1 ≠ y := fun h ↦ ZFSet.notMem_empty u.1 (hdisj (natZF_ic (k + 1))
              (natZF_ic_mem_omega (k + 1)) (natZF_ic k) (natZF_ic_mem_omega k)
              (fun heq ↦ by have := natZF_ic_injective heq; omega) B A hlB hnA ▸
              ZFSet.mem_inter.mpr ⟨huB, h.symm ▸ hyA⟩)
            exact ⟨⟨y, hyV⟩, mem_toVertexSubset.mpr hyD', zfSimpleGraph_adj.mpr
              ⟨fun h ↦ huy (congrArg Subtype.val h),
                upair_comm_ic _ _ ▸ g21_mem_edges_step hM hfamM hnω hnA
                  ((insert_natZF_ic k).symm ▸ hlB) hyA huB⟩⟩
        · exact ⟨v, mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr
            ⟨mem_toVertexSubset.mp hvD, fun h ↦ hvx (ZFSet.mem_singleton.mp h)⟩), hadj⟩
    have hD'eq := hmin D' (isZFDominatingSet_iff.mpr ⟨hD'M, hD'V, hdom'⟩)
      fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1
    exact (ZFSet.mem_sdiff.mp (hD'eq.symm ▸ hxD)).2 (ZFSet.mem_singleton.mpr rfl)
  let R21 : ZFSet.{u} → ZFSet.{u} → Prop := fun n x ↦
    ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧ x ∈ A ∧ x ∈ D
  have hR21 : ZFClass.IsDef M 2 (fun xs ↦ R21 (xs 1).1 (xs 0).1) :=
    (dtConst hrfM).bex htr <| (((dtVar 2).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      ((dtVar 1).mem (dtVar 0)).and ((dtVar 1).mem (dtConst hDM))
  obtain ⟨g, hgM, hg, hgmem⟩ := partial_choice_of_existsUnique_def_rel_ic hM hJM hfamM hR21
    (fun n hnJ ↦ by
      obtain ⟨hnω, A, hAR, hnA, x, hxA, hxD⟩ := ZFSet.mem_sep.mp hnJ
      refine ⟨x, ⟨ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩, A, hAR, hnA, hxA, hxD⟩,
        fun y ⟨_, A', _, hnA', hyA', hyD⟩ ↦ ?_⟩
      obtain rfl : A' = A := (hfam.2 n hnω).unique hnA' hnA
      exact huniq_D hnω hnA hyA' hxA hyD hxD)
    (fun n hnJ A y hnA ⟨_, _, hnA', hyA', _⟩ ↦
      (hfam.2 n (ZFSet.sep_subset hnJ)).unique hnA' hnA ▸ hyA')
  exact hnoPCF ⟨J, hJM, ZFSet.sep_subset, hJInf, g, hgM, hg, hgmem⟩

/-- **Theorem 5.1, `(3) ⇒ (1)`**: If every infinite locally finite connected graph in `M` has a
minimal dominating set in `M`, then König's infinity lemma holds in `M`. -/
theorem konig_of_satisfiesILFCMinimalDominatingSet (hM : M.IsZFModel)
    (h3 : SatisfiesILFCMinimalDominatingSet M) : SatisfiesKonigRayChoice M := by
  rw [satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM,
    satisfiesCountableACFin_iff_satisfiesPartialCountableACFin hM,
    satisfiesPartialCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin hdisj
  by_contra hnoPCF
  obtain ⟨hVM, hEM, hG, hinf, hlf, hconn⟩ := g21_props hM hfamM hfam hne hfin hdisj
  exact g21_not_hasMinimalDominatingSet hM hfamM hfam hne hfin hdisj hnoPCF
    (h3 (g21Verts fam) hVM (g21Edges M fam) hEM hG hinf hlf hconn)

/-! ### 5. Claim 5.3 and `(4) ⇒ (1)` via $G_3$ -/

private lemma ne_insert_self_ic (z : ZFSet.{u}) : z ≠ insert z z := fun h ↦
  lt_irrefl z.rank (ZFSet.rank_lt_of_mem ((congrArg (z ∈ ·) h).mpr (ZFSet.mem_insert z z)))

private lemma g3_isZFGraph_ic (hdisjB : (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅) :
    IsZFGraph (g3Verts fam famB) (g3Edges M fam famB) := isZFGraph_iff.mpr fun e he ↦ by
  have hAB_disj : ∀ {a b}, a ∈ (zfRange fam).sUnion → b ∈ (zfRange famB).sUnion → a ≠ b :=
    fun ha hb heq ↦ ZFSet.notMem_empty _ (hdisjB ▸ ZFSet.mem_inter.mpr ⟨hb, heq ▸ ha⟩)
  rcases (mem_g3Edges.mp he).2 with
      ⟨n, hn, rfl⟩ | ⟨n, hn, A, hAR, _, x, hx, rfl⟩ |
      ⟨_, _, A, hAR, B, hBR, _, _, x, hx, y, hy, rfl⟩
  · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ic.mp hn
    have hn' : insert (natZF_ic.{u} k) (natZF_ic k) ∈ ZFSet.omega :=
      insert_natZF_ic k ▸ natZF_ic_mem_omega (k + 1)
    exact ⟨g3Point fam famB (natZF_ic k),
      mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hn, rfl⟩))),
      g3Point fam famB (insert (natZF_ic k) (natZF_ic k)),
      mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hn', rfl⟩))),
      fun h ↦ ne_insert_self_ic _ (g3Point_inj.mp h), rfl⟩
  · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
    exact ⟨g3Point fam famB n, mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hn, rfl⟩))),
      x, mem_g3Verts.mpr (.inl hxU), fun h ↦ g3Point_notMem_sUnion fam famB n (h ▸ hxU), rfl⟩
  · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
    have hyU := ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩
    exact ⟨x, mem_g3Verts.mpr (.inl hxU), y, mem_g3Verts.mpr (.inr (.inl hyU)),
      hAB_disj hxU hyU, rfl⟩

private lemma not_both_other_incident_of_mem_minimalEdgeCover_ic (hM : M.IsZFModel)
    {V E : ZFSet.{u}} (hG : IsZFGraph V E) {C : ZFSet.{u}} (hC : IsZFMinimalEdgeCover M V E C)
    {e₁ e₂ e₃ u v : ZFSet.{u}} (he₁ : e₁ ∈ C) (he₂ : e₂ ∈ C) (he₃ : e₃ ∈ C)
    (huv : e₁ = {u, v}) (h₂₁ : e₂ ≠ e₁) (h₃₁ : e₃ ≠ e₁) (hu₂ : u ∈ e₂) (hv₃ : v ∈ e₃) :
    False := by
  obtain ⟨hCec, hmin⟩ := isZFMinimalEdgeCover_iff.mp hC
  obtain ⟨hCM, hCE, hec⟩ := isZFEdgeCover_iff.mp hCec
  let C' := C \ {e₁}
  have hC'M : C' ∈ M := hM.isRudimentaryClosed.sdiff_mem hCM
    (hM.isRudimentaryClosed.singleton_mem (hM.isTransitiveClass.mem_of_mem hCM he₁))
  have hC'E : C' ⊆ E := fun _ hz ↦ hCE (ZFSet.mem_sdiff.mp hz).1
  have hmem_toEdgeSym2_of_edge : ∀ {e : ZFSet.{u}} {w : ↥V}, e ∈ C' → w.1 ∈ e →
      ∃ s ∈ toEdgeSym2Set V C', w ∈ s := fun {e w} heC' hwe ↦ by
    obtain ⟨a, haV, b, hbV, hab, rfl⟩ := isZFGraph_iff.mp hG e (hC'E heC')
    refine ⟨s(⟨a, haV⟩, ⟨b, hbV⟩),
      mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ hab (congrArg Subtype.val h), heC'⟩,
      Sym2.mem_iff.mpr ?_⟩
    exact (ZFSet.mem_insert_iff.mp hwe).elim (fun h ↦ .inl (Subtype.ext h))
      (fun h ↦ .inr (Subtype.ext (ZFSet.mem_singleton.mp h)))
  have hec' : IsEdgeCover (zfSimpleGraph V E) (toEdgeSym2Set V C') := by
    rw [isEdgeCover_iff]; refine ⟨fun s hs ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨x, y, hne, rfl, hxy⟩ := mem_toEdgeSym2Set.mp hs
      exact zfSimpleGraph_adj.mpr ⟨hne, hC'E hxy⟩
    · obtain ⟨s, hsC, hws⟩ := ((isEdgeCover_iff _ _).mp hec).2 w
      obtain ⟨a, b, hab, rfl, habC⟩ := mem_toEdgeSym2Set.mp hsC
      by_cases heq : ({a.1, b.1} : ZFSet.{u}) = e₁
      · have hw1 : w.1 ∈ ({u, v} : ZFSet.{u}) := huv ▸ heq ▸ mem_sym2_val_ic hws
        rcases ZFSet.mem_insert_iff.mp hw1 with hwu | hwv
        · exact hmem_toEdgeSym2_of_edge
            (ZFSet.mem_sdiff.mpr ⟨he₂, fun h ↦ h₂₁ (ZFSet.mem_singleton.mp h)⟩) (hwu ▸ hu₂)
        · exact hmem_toEdgeSym2_of_edge
            (ZFSet.mem_sdiff.mpr ⟨he₃, fun h ↦ h₃₁ (ZFSet.mem_singleton.mp h)⟩)
            ((ZFSet.mem_singleton.mp hwv) ▸ hv₃)
      · exact ⟨s(a, b), mk_mem_toEdgeSym2Set_iff.mpr
          ⟨hab, ZFSet.mem_sdiff.mpr ⟨habC, fun h ↦ heq (ZFSet.mem_singleton.mp h)⟩⟩, hws⟩
  have hC'eq := hmin C' (isZFEdgeCover_iff.mpr ⟨hC'M, hC'E, hec'⟩)
    fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1
  exact (ZFSet.mem_sdiff.mp (hC'eq.symm ▸ he₁)).2 (ZFSet.mem_singleton.mpr rfl)

/-- **Claim 5.3**: For any minimal edge cover `C` of $G_3$ in `M` and distinct $\varepsilon_1,
\varepsilon_2$, at most one $x$ has both $\{x, \varepsilon_1\} \in C$ and
$\{x, \varepsilon_2\} \in C$. -/
theorem g3_minimalEdgeCover_pair_inter_subsingleton (hM : M.IsZFModel)
    (hdisjB : (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅)
    {C ε₁ ε₂ : ZFSet.{u}}
    (hC : IsZFMinimalEdgeCover M (g3Verts fam famB) (g3Edges M fam famB) C) (hne : ε₁ ≠ ε₂) :
    {x : ZFSet.{u} | ({x, ε₁} : ZFSet.{u}) ∈ C ∧ ({x, ε₂} : ZFSet.{u}) ∈ C}.Subsingleton := by
  rintro x₁ ⟨hx₁₁, hx₁₂⟩ x₂ ⟨hx₂₁, hx₂₂⟩
  by_contra hxne
  have h21 : ({x₁, ε₂} : ZFSet.{u}) ≠ {x₁, ε₁} := fun h ↦ by
    rcases upair_eq_iff_ic.mp h with ⟨_, h'⟩ | ⟨h1, h2⟩
    · exact hne h'.symm
    · exact hne (h2.trans h1).symm
  have h31 : ({x₂, ε₁} : ZFSet.{u}) ≠ {x₁, ε₁} := fun h ↦ by
    rcases upair_eq_iff_ic.mp h with ⟨h', _⟩ | ⟨h1, h2⟩
    · exact hxne h'.symm
    · exact hxne (h1.trans h2).symm
  exact not_both_other_incident_of_mem_minimalEdgeCover_ic hM (g3_isZFGraph_ic hdisjB) hC
    hx₁₁ hx₁₂ hx₂₁ rfl h21 h31 (ZFSet.mem_insert _ _)
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

/-- **Theorem 5.1, `(4) ⇒ (1)`**: If every infinite locally finite connected graph in `M` has a
minimal edge cover in `M`, then König's infinity lemma holds in `M`. -/
theorem konig_of_satisfiesILFCMinimalEdgeCover (hM : M.IsZFModel)
    (h4 : SatisfiesILFCMinimalEdgeCover M) : SatisfiesKonigRayChoice M := by
  rw [satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM,
    satisfiesCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin hdisj
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨famB, hfamBM, famR, hfamRM, hfB, hfR, hdisjB, hpdisjB, hfibB⟩ :=
    exists_disjoint_finite_wellOrdered_no_surjection_family hM hrud.omega_mem hfamM hfam hfin
  have hBfin : ∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ famB → Finite ↥B := fun i hi B hiB ↦ by
    obtain ⟨A, hiA, _⟩ := hfam.2 i hi; obtain ⟨R, hiR, _⟩ := hfR.2 i hi
    exact (hfibB i hi A B R hiA hiB hiR).2.2.2.1
  obtain ⟨hVM, hEM, hG, hinf, hlf, hconn⟩ :=
    g3_props hM hfamM hfam hfamBM hfB hdisjB hpdisjB hne hfin hBfin hdisj
  obtain ⟨C, hCmin⟩ := hasMinimalEdgeCover_iff.mp
    (h4 (g3Verts fam famB) hVM (g3Edges M fam famB) hEM hG hinf hlf hconn)
  obtain ⟨hCec, _⟩ := isZFMinimalEdgeCover_iff.mp hCmin
  obtain ⟨hCM, hCE, hec⟩ := isZFEdgeCover_iff.mp hCec
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hrfBM : zfRange famB ∈ M := zfRange_mem hM hfamBM
  have hrfRM : zfRange famR ∈ M := zfRange_mem hM hfamRM
  let GoodPair : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun A ε₁ ε₂ ↦
    ε₁ ≠ ε₂ ∧ ∃ x ∈ A, ({x, ε₁} : ZFSet.{u}) ∈ C ∧ ({x, ε₂} : ZFSet.{u}) ∈ C
  let R3 : ZFSet.{u} → ZFSet.{u} → Prop := fun i x ↦
    ∃ A ∈ zfRange fam, ∃ B ∈ zfRange famB, ∃ R ∈ zfRange famR,
      ZFSet.pair i A ∈ fam ∧ ZFSet.pair i B ∈ famB ∧ ZFSet.pair i R ∈ famR ∧
      x ∈ A ∧ ∃ ε₁ ∈ B, ∃ ε₂ ∈ B,
      ε₁ ≠ ε₂ ∧ ({x, ε₁} : ZFSet.{u}) ∈ C ∧ ({x, ε₂} : ZFSet.{u}) ∈ C ∧
      ∀ ε₁' ∈ B, ∀ ε₂' ∈ B, GoodPair A ε₁' ε₂' →
        ZFSet.pair ε₁' ε₁ ∉ R ∧ (ε₁' = ε₁ → ZFSet.pair ε₂' ε₂ ∉ R)
  have hR3 : ZFClass.IsDef M 2 (fun xs ↦ R3 (xs 1).1 (xs 0).1) :=
    (dtConst hrfM).bex htr <| (dtConst hrfBM).bex htr <| (dtConst hrfRM).bex htr <|
      (((dtVar 4).pair hM (dtVar 2)).mem (dtConst hfamM)).and <|
      (((dtVar 4).pair hM (dtVar 1)).mem (dtConst hfamBM)).and <|
      (((dtVar 4).pair hM (dtVar 0)).mem (dtConst hfamRM)).and <|
      ((dtVar 3).mem (dtVar 2)).and <|
      (dtVar 1).bex htr <| (dtVar 2).bex htr <|
        ((dtVar 1).eq (dtVar 0)).not.and <|
        (((dtVar 5).upair hM (dtVar 1)).mem (dtConst hCM)).and <|
        (((dtVar 5).upair hM (dtVar 0)).mem (dtConst hCM)).and <|
        (dtVar 3).ball htr <| (dtVar 4).ball htr <|
          ((((dtVar 1).eq (dtVar 0)).not.and <| (dtVar 6).bex htr <|
            (((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM)).and
            (((dtVar 0).upair hM (dtVar 1)).mem (dtConst hCM))).imp <|
            (((dtVar 1).pair hM (dtVar 3)).mem (dtVar 4)).not.and
            (((dtVar 1).eq (dtVar 3)).imp (((dtVar 0).pair hM (dtVar 2)).mem (dtVar 4)).not))
  refine partial_choice_of_existsUnique_def_rel_ic hM hrud.omega_mem hfamM hR3 (fun i hi ↦ ?_)
    fun i hi A y hiA ⟨A', _, B', _, R', _, hiA', _, _, hyA', _⟩ ↦
      (hfam.2 i hi).unique hiA' hiA ▸ hyA'
  obtain ⟨A, hiA, _⟩ := hfam.2 i hi
  obtain ⟨B, hiB, _⟩ := hfB.2 i hi
  obtain ⟨R, hiR, _⟩ := hfR.2 i hi
  obtain ⟨hBne, _, hwoR, _, _, hnoSurj⟩ := hfibB i hi A B R hiA hiB hiR
  have hAM : A ∈ M := ZFSet.pair_right_mem htr (htr.mem_of_mem hfamM hiA)
  have hBM : B ∈ M := ZFSet.pair_right_mem htr (htr.mem_of_mem hfamBM hiB)
  let PA : ZFSet.{u} := A.powerset.sep (· ∈ M)
  have hPAM : PA ∈ M := hM.satisfiesPowerset _ hAM
  let Rf : ZFSet.{u} → ZFSet.{u} → Prop := fun ε S ↦
    ∀ z ∈ A, (z ∈ S → ({z, ε} : ZFSet.{u}) ∈ C) ∧ (({z, ε} : ZFSet.{u}) ∈ C → z ∈ S)
  have hRf : ZFClass.IsDef M 2 (fun xs ↦ Rf (xs 1).1 (xs 0).1) :=
    (dtConst hAM).ball htr <|
      (((dtVar 0).mem (dtVar 1)).imp (((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM))).and
      ((((dtVar 0).upair hM (dtVar 2)).mem (dtConst hCM)).imp ((dtVar 0).mem (dtVar 1)))
  let fi : ZFSet.{u} := (B.prod PA).sep fun p ↦ ∃ ε ∈ B, ∃ S ∈ PA, p = ZFSet.pair ε S ∧ Rf ε S
  have hfiM : fi ∈ M := sep_graph_mem_isDef_ic hM hBM hPAM hRf
  have hfi_iff : ∀ {ε S}, ε ∈ B → S ∈ PA → (ZFSet.pair ε S ∈ fi ↔ Rf ε S) := fun hε hS ↦
    ZFSet.mem_sep.trans ⟨fun ⟨_, _, _, _, _, hp, h⟩ ↦
        let ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; h,
      fun h ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hε, hS⟩, _, hε, _, hS, rfl, h⟩⟩
  have hfi : ZFSet.IsFunc B PA fi := ⟨ZFSet.sep_subset, fun ε hε ↦ by
    let Sε : ZFSet.{u} := A.sep fun z ↦ ({z, ε} : ZFSet.{u}) ∈ C
    have hεM : ε ∈ M := htr.mem_of_mem hBM hε
    have hSεM : Sε ∈ M := sep_mem_isDef_ic hM hAM <|
      ((dtVar 0).upair hM (dtConst hεM)).mem (dtConst hCM)
    have hSεP : Sε ∈ PA := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hSεM⟩
    refine ⟨Sε, (hfi_iff hε hSεP).mpr fun z hzA ↦
        ⟨fun h ↦ (ZFSet.mem_sep.mp h).2, fun h ↦ ZFSet.mem_sep.mpr ⟨hzA, h⟩⟩, fun S' hS' ↦ ?_⟩
    have hS'P : S' ∈ PA := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hS')).2
    have hRf' := (hfi_iff hε hS'P).mp hS'
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzA : z ∈ A := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hS'P).1 hz
      exact ZFSet.mem_sep.mpr ⟨hzA, (hRf' z hzA).1 hz⟩
    · obtain ⟨hzA, hze⟩ := ZFSet.mem_sep.mp hz; exact (hRf' z hzA).2 hze⟩
  have hval : ∀ ε ∈ B, ∀ S, ZFSet.pair ε S ∈ fi → S ⊆ A ∧ S.Nonempty := fun ε hε S hεS ↦ by
    have hSP : S ∈ PA := (ZFSet.pair_mem_prod.mp (hfi.1 hεS)).2
    have hSA : S ⊆ A := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hSP).1
    refine ⟨hSA, ?_⟩
    have hεV : ε ∈ g3Verts fam famB :=
      mem_g3Verts.mpr (.inr (.inl (ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨i, hiB⟩, hε⟩)))
    obtain ⟨s, hsC, hεs⟩ := ((isEdgeCover_iff _ _).mp hec).2 ⟨ε, hεV⟩
    obtain ⟨u, v, _, rfl, huvC⟩ := mem_toEdgeSym2Set.mp hsC
    obtain ⟨a, haA, hp⟩ := g3_B_nbr_mem_A hfam hdisjB hpdisjB hi hiA hiB hε
      (hCE huvC) (mem_sym2_val_ic hεs)
    exact ⟨a, ((hfi_iff hε hSP).mp hεS a haA).2 (hp ▸ huvC)⟩
  obtain ⟨ε'₁, hε'₁B, ε'₂, hε'₂B, hε'ne, S₁, S₂, hS₁, hS₂, x₀, hx₀⟩ :=
    exists_ne_inter_nonempty_of_no_surjection_of_isFunc hM hAM hBM
      ((ZFSet.eq_empty_or_nonempty B).resolve_left hBne)
      (fun ⟨g, hgM, hg, hs⟩ ↦ hnoSurj ⟨g, hgM, isZFSurjection_iff.mpr ⟨hg, hs⟩⟩) hfiM hfi hval
  obtain ⟨hx₀₁, hx₀₂⟩ := ZFSet.mem_inter.mp hx₀
  have hgood₀ : GoodPair A ε'₁ ε'₂ :=
    ⟨hε'ne, x₀, (hval ε'₁ hε'₁B S₁ hS₁).1 hx₀₁,
      ((hfi_iff hε'₁B (ZFSet.pair_mem_prod.mp (hfi.1 hS₁)).2).mp hS₁ x₀
        ((hval ε'₁ hε'₁B S₁ hS₁).1 hx₀₁)).1 hx₀₁,
      ((hfi_iff hε'₂B (ZFSet.pair_mem_prod.mp (hfi.1 hS₂)).2).mp hS₂ x₀
        ((hval ε'₂ hε'₂B S₂ hS₂).1 hx₀₂)).1 hx₀₂⟩
  obtain ⟨ε₁, ⟨v₀, hv₀⟩, hε₁_min⟩ := hwoR.wf.has_min {u : ↥B | ∃ v : ↥B, GoodPair A u.1 v.1}
    ⟨⟨ε'₁, hε'₁B⟩, ⟨ε'₂, hε'₂B⟩, hgood₀⟩
  obtain ⟨ε₂, hε₂_good, hε₂_min⟩ := hwoR.wf.has_min {v : ↥B | GoodPair A ε₁.1 v.1} ⟨v₀, hv₀⟩
  have hlex_min : ∀ ε₁' ∈ B, ∀ ε₂' ∈ B, GoodPair A ε₁' ε₂' →
      ZFSet.pair ε₁' ε₁.1 ∉ R ∧ (ε₁' = ε₁.1 → ZFSet.pair ε₂' ε₂.1 ∉ R) :=
    fun ε₁' h₁' ε₂' h₂' hg ↦ ⟨fun hlt ↦ hε₁_min ⟨ε₁', h₁'⟩ ⟨⟨ε₂', h₂'⟩, hg⟩ hlt,
      fun heq hlt ↦ hε₂_min ⟨ε₂', h₂'⟩ (heq ▸ hg) hlt⟩
  have ⟨hε₁₂ne, x, hxA, hxC₁, hxC₂⟩ := hε₂_good
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have hBR : B ∈ zfRange famB := mem_zfRange.mpr ⟨i, hiB⟩
  have hRR : R ∈ zfRange famR := mem_zfRange.mpr ⟨i, hiR⟩
  refine ⟨x, ⟨ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩, A, hAR, B, hBR, R, hRR, hiA, hiB, hiR, hxA,
      ε₁.1, ε₁.2, ε₂.1, ε₂.2, hε₁₂ne, hxC₁, hxC₂, hlex_min⟩,
    fun y ⟨_, A', _, B', _, R', _, hiA', hiB', hiR', hyA', δ₁, hδ₁B, δ₂, hδ₂B,
      hδne, hyC₁, hyC₂, hδ_min⟩ ↦ ?_⟩
  have hAeq : A' = A := (hfam.2 i hi).unique hiA' hiA
  have hBeq : B' = B := (hfB.2 i hi).unique hiB' hiB
  have hReq : R' = R := (hfR.2 i hi).unique hiR' hiR
  rw [hAeq] at hyA'
  rw [hBeq] at hδ₁B hδ₂B
  rw [hAeq, hBeq, hReq] at hδ_min
  have hδ₁_eq : (⟨δ₁, hδ₁B⟩ : ↥B) = ε₁ :=
    hwoR.trichotomous ⟨δ₁, hδ₁B⟩ ε₁
      (hlex_min δ₁ hδ₁B δ₂ hδ₂B ⟨hδne, y, hyA', hyC₁, hyC₂⟩).1
      (hδ_min ε₁.1 ε₁.2 ε₂.1 ε₂.2 hε₂_good).1
  have hδ₁_val : δ₁ = ε₁.1 := congrArg Subtype.val hδ₁_eq
  have hδ₂_eq : (⟨δ₂, hδ₂B⟩ : ↥B) = ε₂ :=
    hwoR.trichotomous ⟨δ₂, hδ₂B⟩ ε₂
      ((hlex_min δ₁ hδ₁B δ₂ hδ₂B ⟨hδne, y, hyA', hyC₁, hyC₂⟩).2 hδ₁_val)
      ((hδ_min ε₁.1 ε₁.2 ε₂.1 ε₂.2 hε₂_good).2 hδ₁_val.symm)
  have hδ₂_val : δ₂ = ε₂.1 := congrArg Subtype.val hδ₂_eq
  rw [hδ₁_val] at hyC₁; rw [hδ₂_val] at hyC₂
  exact g3_minimalEdgeCover_pair_inter_subsingleton hM hdisjB hCmin hε₁₂ne
    ⟨hyC₁, hyC₂⟩ ⟨hxC₁, hxC₂⟩

/-! ### 6. Maximal Matchings, the $G_4$ $|A_i| = 1$ Erratum, Sharp Repair, and `(5) ⇒ (1)` -/

/-- **Erratum counterexample for the $G_4$ step when $|A_i| = 1$**: in every transitive
$\mathsf{ZF}$ model `M`, there exist a disjoint countable family `fam` of singleton sets in `M`
and a maximal matching `M₀` of $G_4$ in `M` containing no edge $\{r_i, x\}$ for any $i \in \omega$
and $x \in A_i$. -/
theorem g4_maximalMatching_counterexample_of_card_one (hM : M.IsZFModel) :
    ∃ U fam M₀ : ZFSet.{u}, fam ∈ M ∧ ZFSet.IsFunc ZFSet.omega U fam ∧
      (∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅ ∧ Finite ↥A ∧ Nat.card ↥A = 1) ∧
      (∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
        ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅) ∧
      IsZFMaximalMatching M (g4Verts fam) (g4Edges M fam) M₀ ∧
      ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → ∀ x ∈ A,
        ({g4RPoint fam i, x} : ZFSet.{u}) ∉ M₀ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let P₀ : ZFSet.{u} := ({∅} : ZFSet.{u}).prod ZFSet.omega
  have hP₀M : P₀ ∈ M := hrud.prod_mem (hrud.singleton_mem hrud.empty_mem) hrud.omega_mem
  let U₀ : ZFSet.{u} := P₀.powerset.sep (· ∈ M)
  have hU₀M : U₀ ∈ M := hM.satisfiesPowerset _ hP₀M
  let fam₀ : ZFSet.{u} := (ZFSet.omega.prod U₀).sep fun p ↦
    ∃ n ∈ ZFSet.omega, p = ZFSet.pair n {ZFSet.pair ∅ n}
  have hfam₀M : fam₀ ∈ M := sep_mem_isDef_ic hM (hrud.prod_mem hrud.omega_mem hU₀M) <|
    (dtConst hrud.omega_mem).bex htr <|
      (dtVar 1).eq ((dtVar 0).pair hM (((dtConst hrud.empty_mem).pair hM (dtVar 0)).singleton hM))
  have hsingU : ∀ {n : ZFSet.{u}}, n ∈ ZFSet.omega → ({ZFSet.pair ∅ n} : ZFSet.{u}) ∈ U₀ :=
    fun {n} hn ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hz ↦
        (ZFSet.mem_singleton.mp hz) ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hn⟩,
      hrud.singleton_mem (hrud.pair_mem hrud.empty_mem (hrud.mem_of_mem_omega hn))⟩
  have hfam₀_iff : ∀ {n A}, n ∈ ZFSet.omega →
      (ZFSet.pair n A ∈ fam₀ ↔ A = {ZFSet.pair ∅ n}) := fun {n A} hn ↦
    ZFSet.mem_sep.trans ⟨fun ⟨_, m, _, hp⟩ ↦ let ⟨hmn, hAm⟩ := ZFSet.pair_injective hp
        hAm.trans (congrArg (fun k ↦ ({ZFSet.pair ∅ k} : ZFSet.{u})) hmn.symm),
      fun h ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hn, h ▸ hsingU hn⟩, n, hn, h ▸ rfl⟩⟩
  have hfam₀ : ZFSet.IsFunc ZFSet.omega U₀ fam₀ := ⟨ZFSet.sep_subset, fun n hn ↦
    ⟨{ZFSet.pair ∅ n}, (hfam₀_iff hn).mpr rfl, fun _ h ↦ (hfam₀_iff hn).mp h⟩⟩
  have hcard1 : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam₀ →
      A ≠ ∅ ∧ Finite ↥A ∧ Nat.card ↥A = 1 := fun n hn A hnA ↦ by
    obtain rfl := (hfam₀_iff hn).mp hnA
    have _ : Unique ↥({ZFSet.pair ∅ n} : ZFSet.{u}) :=
      ⟨⟨⟨ZFSet.pair ∅ n, ZFSet.mem_singleton.mpr rfl⟩⟩,
        fun x ↦ Subtype.ext (ZFSet.mem_singleton.mp x.2)⟩
    exact ⟨fun h0 ↦ by
        have hm : ZFSet.pair ∅ n ∈ ({ZFSet.pair ∅ n} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
        rw [h0] at hm; exact ZFSet.notMem_empty _ hm,
      inferInstance, Nat.card_unique⟩
  have hdisj₀ : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam₀ → ZFSet.pair m B ∈ fam₀ → A ∩ B = ∅ :=
    fun n hn m hm hne A B hnA hmB ↦ by
    obtain rfl := (hfam₀_iff hn).mp hnA; obtain rfl := (hfam₀_iff hm).mp hmB
    ext z; simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false]; rintro ⟨h1, h2⟩
    exact hne (ZFSet.pair_injective ((ZFSet.mem_singleton.mp h1).symm.trans
      (ZFSet.mem_singleton.mp h2))).2
  obtain ⟨hVM, hEM, hG, _, _, _⟩ := g4_props hM hfam₀M hfam₀
    (fun n hn A hnA ↦ (hcard1 n hn A hnA).1) (fun n hn A hnA ↦ (hcard1 n hn A hnA).2.1) hdisj₀
  have hrfM : zfRange fam₀ ∈ M := zfRange_mem hM hfam₀M
  have hUM : (zfRange fam₀).sUnion ∈ M := hrud.sUnion_mem hrfM
  let M_bad : ZFSet.{u} := (g4Edges M fam₀).sep fun e ↦
    ∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam₀, ZFSet.pair n A ∈ fam₀ ∧
      ∃ x ∈ A, e = {g4TPoint fam₀ n, x}
  have hBadDef : ZFClass.IsDef M 1 (fun xs ↦
      ∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam₀, ZFSet.pair n A ∈ fam₀ ∧
        ∃ x ∈ A, (xs 0).1 = {ZFSet.pair (zfRange fam₀).sUnion (ZFSet.pair ∅ n), x}) :=
    (dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfam₀M)).and <|
      (dtVar 0).bex htr <| (dtVar 3).eq
        (((dtConst hUM).pair hM ((dtConst hrud.empty_mem).pair hM (dtVar 2))).upair hM (dtVar 0))
  have hM_bad_M : M_bad ∈ M := sep_mem_isDef_ic hM hEM <|
    hBadDef.congr fun _ ↦ by simp only [g4TPoint_def]
  have hbad_mem : ∀ {n : ZFSet.{u}}, n ∈ ZFSet.omega →
      ({g4TPoint fam₀ n, ZFSet.pair ∅ n} : ZFSet.{u}) ∈ M_bad := fun {n} hn ↦ by
    have hnA : ZFSet.pair n {ZFSet.pair ∅ n} ∈ fam₀ := (hfam₀_iff hn).mpr rfl
    exact ZFSet.mem_sep.mpr ⟨g4_mem_edges_t_A hM hfam₀M hn hnA (ZFSet.mem_singleton.mpr rfl),
      n, hn, _, mem_zfRange.mpr ⟨n, hnA⟩, hnA, ZFSet.pair ∅ n, ZFSet.mem_singleton.mpr rfl, rfl⟩
  have hmat : (zfSimpleGraph (g4Verts fam₀) (g4Edges M fam₀)).IsMatchingSet
      (toEdgeSym2Set (g4Verts fam₀) M_bad) := by
    rw [SimpleGraph.isMatchingSet_iff]
    refine ⟨fun s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    · obtain ⟨x, y, hne, rfl, hxy⟩ := mem_toEdgeSym2Set.mp hs
      exact zfSimpleGraph_adj.mpr ⟨hne, ZFSet.sep_subset hxy⟩
    · obtain ⟨a₁, b₁, _, rfl, ha₁b₁⟩ := mem_toEdgeSym2Set.mp he₁
      obtain ⟨a₂, b₂, _, rfl, ha₂b₂⟩ := mem_toEdgeSym2Set.mp he₂
      obtain ⟨_, n₁, hn₁, A₁, _, hn₁A₁, x₁, hx₁, he₁_eq⟩ := ZFSet.mem_sep.mp ha₁b₁
      obtain ⟨_, n₂, hn₂, A₂, _, hn₂A₂, x₂, hx₂, he₂_eq⟩ := ZFSet.mem_sep.mp ha₂b₂
      have hw1' : w.1 ∈ ({g4TPoint fam₀ n₁, x₁} : ZFSet.{u}) := he₁_eq ▸ mem_sym2_val_ic hw₁
      have hw2' : w.1 ∈ ({g4TPoint fam₀ n₂, x₂} : ZFSet.{u}) := he₂_eq ▸ mem_sym2_val_ic hw₂
      have he_eq : ({g4TPoint fam₀ n₁, x₁} : ZFSet.{u}) = {g4TPoint fam₀ n₂, x₂} → False :=
        fun h ↦ hne (Sym2.eq_iff.mpr
          ((upair_eq_iff_ic.mp (he₁_eq.trans (h.trans he₂_eq.symm))).imp
            (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)))
      rcases ZFSet.mem_insert_iff.mp hw1' with hw1t | hw1x <;>
        rcases ZFSet.mem_insert_iff.mp hw2' with hw2t | hw2x
      · obtain rfl : n₁ = n₂ := g4TPoint_inj.mp (hw1t.symm.trans hw2t)
        obtain rfl := (hfam₀_iff hn₁).mp hn₁A₁; obtain rfl := (hfam₀_iff hn₁).mp hn₂A₂
        obtain rfl := ZFSet.mem_singleton.mp hx₁; obtain rfl := ZFSet.mem_singleton.mp hx₂
        exact he_eq rfl
      · exact g4TPoint_notMem_sUnion fam₀ n₁
          (hw1t.symm.trans (ZFSet.mem_singleton.mp hw2x) ▸
            ZFSet.mem_sUnion.mpr ⟨A₂, mem_zfRange.mpr ⟨n₂, hn₂A₂⟩, hx₂⟩)
      · exact g4TPoint_notMem_sUnion fam₀ n₂
          (hw2t.symm.trans (ZFSet.mem_singleton.mp hw1x) ▸
            ZFSet.mem_sUnion.mpr ⟨A₁, mem_zfRange.mpr ⟨n₁, hn₁A₁⟩, hx₁⟩)
      · obtain rfl := ZFSet.mem_singleton.mp hw1x
        obtain rfl := ZFSet.mem_singleton.mp hw2x
        obtain rfl := unique_index_of_disjoint_ic hdisj₀ hn₁ hn₂ hn₁A₁ hn₂A₂ hx₁ hx₂
        exact he_eq rfl
  have hmaxMat : (zfSimpleGraph (g4Verts fam₀) (g4Edges M fam₀)).IsMaximalMatchingSet
      (toEdgeSym2Set (g4Verts fam₀) M_bad) := by
    rw [SimpleGraph.isMaximalMatchingSet_iff]; refine ⟨hmat, fun x y hadj ↦ ?_⟩
    have hmatch_t : ∀ {n : ZFSet.{u}} {v : ↥(g4Verts fam₀)}, n ∈ ZFSet.omega →
        v.1 = g4TPoint fam₀ n → ∃ e ∈ toEdgeSym2Set (g4Verts fam₀) M_bad, v ∈ e :=
      fun {n v} hn hvt ↦ by
        let z := ZFSet.pair (∅ : ZFSet.{u}) n
        have hzV : z ∈ g4Verts fam₀ := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr
          ⟨{z}, mem_zfRange.mpr ⟨n, (hfam₀_iff hn).mpr rfl⟩, ZFSet.mem_singleton.mpr rfl⟩))
        refine ⟨s(v, ⟨z, hzV⟩), mk_mem_toEdgeSym2Set_iff.mpr
          ⟨fun h ↦ g4TPoint_notMem_sUnion fam₀ n (hvt ▸ (congrArg Subtype.val h).symm ▸
              ZFSet.mem_sUnion.mpr ⟨{z}, mem_zfRange.mpr ⟨n, (hfam₀_iff hn).mpr rfl⟩,
                ZFSet.mem_singleton.mpr rfl⟩),
            hvt ▸ hbad_mem hn⟩, Sym2.mem_mk_left _ _⟩
    rcases (mem_g4Edges.mp (zfSimpleGraph_adj.mp hadj).2).2 with
        ⟨n, hn, hp⟩ | ⟨n, hn, _, _, _, a, _, hp⟩ | ⟨n, hn, A, _, hnA, a, ha, hp⟩
    · have hx_in : x.1 ∈ ({g4TPoint fam₀ n, g4TPoint fam₀ (insert n n)} : ZFSet.{u}) :=
        hp ▸ ZFSet.mem_insert _ _
      rcases ZFSet.mem_insert_iff.mp hx_in with hxt | hxs
      · exact Or.inl (hmatch_t hn hxt)
      · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ic.mp hn
        exact Or.inl (hmatch_t (insert_natZF_ic k ▸ natZF_ic_mem_omega (k + 1))
          (ZFSet.mem_singleton.mp hxs))
    · have hx_in : x.1 ∈ ({g4TPoint fam₀ n, a} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
      rcases ZFSet.mem_insert_iff.mp hx_in with hxt | hxa
      · exact Or.inl (hmatch_t hn hxt)
      · have hy_in : y.1 ∈ ({g4TPoint fam₀ n, a} : ZFSet.{u}) :=
          hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
        rcases ZFSet.mem_insert_iff.mp hy_in with hyt | hya
        · exact Or.inr (hmatch_t hn hyt)
        · exact (hadj.ne (Subtype.ext ((ZFSet.mem_singleton.mp hxa).trans
            (ZFSet.mem_singleton.mp hya).symm))).elim
    · have hx_in : x.1 ∈ ({g4RPoint fam₀ n, a} : ZFSet.{u}) := hp ▸ ZFSet.mem_insert _ _
      have hy_in : y.1 ∈ ({g4RPoint fam₀ n, a} : ZFSet.{u}) :=
        hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
      have hmatch_a : ∀ {v : ↥(g4Verts fam₀)}, v.1 = a →
          ∃ e ∈ toEdgeSym2Set (g4Verts fam₀) M_bad, v ∈ e := fun {v} hva ↦ by
        obtain rfl := (hfam₀_iff hn).mp hnA
        obtain rfl := ZFSet.mem_singleton.mp ha
        have htV : g4TPoint fam₀ n ∈ g4Verts fam₀ :=
          mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨n, hn, rfl⟩)))
        refine ⟨s(v, ⟨g4TPoint fam₀ n, htV⟩), mk_mem_toEdgeSym2Set_iff.mpr
          ⟨fun h ↦ g4TPoint_notMem_sUnion fam₀ n (by
              rw [show g4TPoint fam₀ n = ZFSet.pair ∅ n from
                (congrArg Subtype.val h).symm.trans hva]
              exact ZFSet.mem_sUnion.mpr ⟨{ZFSet.pair ∅ n},
                mem_zfRange.mpr ⟨n, (hfam₀_iff hn).mpr rfl⟩, ZFSet.mem_singleton.mpr rfl⟩),
            upair_comm_ic _ _ ▸ hva ▸ hbad_mem hn⟩, Sym2.mem_mk_left _ _⟩
      rcases ZFSet.mem_insert_iff.mp hx_in with hxr | hxa
      · rcases ZFSet.mem_insert_iff.mp hy_in with hyr | hya
        · exact (hadj.ne (Subtype.ext (hxr.trans hyr.symm))).elim
        · exact Or.inr (hmatch_a (ZFSet.mem_singleton.mp hya))
      · exact Or.inl (hmatch_a (ZFSet.mem_singleton.mp hxa))
  refine ⟨U₀, fam₀, M_bad, hfam₀M, hfam₀, hcard1, hdisj₀,
    (isZFMaximalMatching_iff_isMaximalMatchingSet htr hrud hG hEM).mpr
      ⟨hM_bad_M, ZFSet.sep_subset, hmaxMat⟩,
    fun i _ A _ x _ hbad ↦ ?_⟩
  obtain ⟨_, n, _, A', hA'R, _, x', hx'A', heq⟩ := ZFSet.mem_sep.mp hbad
  rcases upair_eq_iff_ic.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact g4TPoint_ne_g4RPoint fam₀ n i h1.symm
  · exact g4RPoint_notMem_sUnion fam₀ i (h1 ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx'A'⟩)

/-- **Sharp $G_4$ repair ($2 \le |A_i|$)**: whenever $|A_i| \ge 2$, every maximal matching `M₀`
of $G_4$ in `M` matches `r_i` to a unique vertex `x ∈ A_i`. -/
theorem g4_maximalMatching_unique_of_two_le_card (hM : M.IsZFModel) (hfamM : fam ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    {M₀ A : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam)
    (hcard : 2 ≤ Nat.card ↥A) (hM₀ : IsZFMaximalMatching M (g4Verts fam) (g4Edges M fam) M₀) :
    ∃! x : ZFSet.{u}, x ∈ A ∧ ({g4RPoint fam i, x} : ZFSet.{u}) ∈ M₀ := by
  obtain ⟨u, huA, v, hvA, huv⟩ : ∃ u ∈ A, ∃ v ∈ A, u ≠ v := by
    by_contra! hsub
    have _ : Subsingleton ↥A := ⟨fun x y ↦ Subtype.ext (hsub x.1 x.2 y.1 y.2)⟩
    rcases isEmpty_or_nonempty ↥A with _ | hneA
    · rw [Nat.card_of_isEmpty] at hcard; omega
    · obtain ⟨a⟩ := hneA; have _ : Unique ↥A := uniqueOfSubsingleton a
      rw [Nat.card_unique] at hcard; omega
  obtain ⟨hM₀mat, hmax⟩ := isZFMaximalMatching_iff.mp hM₀
  obtain ⟨hM₀M, hM₀E, hmat⟩ := isZFMatching_iff.mp hM₀mat
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have htV : g4TPoint fam i ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨i, hi, rfl⟩)))
  have hrV : g4RPoint fam i ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inl (mem_g4RVerts.mpr ⟨i, hi, rfl⟩)))
  have huV : u ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, huA⟩))
  have hvV : v ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hvA⟩))
  have htu_ne : (⟨g4TPoint fam i, htV⟩ : ↥(g4Verts fam)) ≠ ⟨u, huV⟩ := fun h ↦
    g4TPoint_notMem_sUnion fam i
      ((show g4TPoint fam i = u from congrArg Subtype.val h) ▸
        ZFSet.mem_sUnion.mpr ⟨A, hAR, huA⟩)
  have htv_ne : (⟨g4TPoint fam i, htV⟩ : ↥(g4Verts fam)) ≠ ⟨v, hvV⟩ := fun h ↦
    g4TPoint_notMem_sUnion fam i
      ((show g4TPoint fam i = v from congrArg Subtype.val h) ▸
        ZFSet.mem_sUnion.mpr ⟨A, hAR, hvA⟩)
  have huv_ne : (⟨u, huV⟩ : ↥(g4Verts fam)) ≠ ⟨v, hvV⟩ := fun h ↦ huv (congrArg Subtype.val h)
  have hnot_both : ¬ (({g4TPoint fam i, u} : ZFSet.{u}) ∈ M₀ ∧
      ({g4TPoint fam i, v} : ZFSet.{u}) ∈ M₀) := by
    rintro ⟨htu, htv⟩
    have hdis := ((SimpleGraph.isMatchingSet_iff _ _).mp hmat).2
      (mk_mem_toEdgeSym2Set_iff.mpr ⟨htu_ne, htu⟩)
      (mk_mem_toEdgeSym2Set_iff.mpr ⟨htv_ne, htv⟩)
      fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨heq, _⟩
        · exact huv_ne heq
        · exact htv_ne heq
    exact Set.disjoint_left.mp hdis (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  obtain ⟨x', hx'A, hx'V, hx'T⟩ :
      ∃ x' ∈ A, ∃ _ : x' ∈ g4Verts fam, ({g4TPoint fam i, x'} : ZFSet.{u}) ∉ M₀ := by
    by_cases h : ({g4TPoint fam i, u} : ZFSet.{u}) ∈ M₀
    · exact ⟨v, hvA, hvV, fun hv ↦ hnot_both ⟨h, hv⟩⟩
    · exact ⟨u, huA, huV, h⟩
  have hex : ∃ x ∈ A, ({g4RPoint fam i, x} : ZFSet.{u}) ∈ M₀ := by
    by_contra! hno
    have hr_edge : ({g4RPoint fam i, x'} : ZFSet.{u}) ∈ g4Edges M fam :=
      g4_mem_edges_r_A hM hfamM hi hiA hx'A
    let M' : ZFSet.{u} := insert ({g4RPoint fam i, x'} : ZFSet.{u}) M₀
    have hM'M : M' ∈ M := hM.isRudimentaryClosed.insert_mem
      (hM.isTransitiveClass.mem_of_mem (g4Edges_mem hM hfamM) hr_edge) hM₀M
    have hM'E : M' ⊆ g4Edges M fam := fun _ hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hr_edge) (fun h ↦ hM₀E h)
    have havoid : ∀ e ∈ M₀, g4RPoint fam i ∉ e ∧ x' ∉ e := fun e heM₀ ↦ ⟨fun hre ↦ by
        obtain ⟨y, hyA, rfl⟩ := g4_R_nbr_mem_A hfam hi hiA (hM₀E heM₀) hre
        exact hno y hyA heM₀,
      fun hx'e ↦ by
        rcases g4_A_nbr_cases hdisj hi hiA hx'A (hM₀E heM₀) hx'e with rfl | rfl
        · exact hx'T heM₀
        · exact hno x' hx'A heM₀⟩
    have hmat' : (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).IsMatchingSet
        (toEdgeSym2Set (g4Verts fam) M') := by
      rw [SimpleGraph.isMatchingSet_iff]
      refine ⟨fun s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
      · obtain ⟨a, b, hab, rfl, habM'⟩ := mem_toEdgeSym2Set.mp hs
        exact zfSimpleGraph_adj.mpr ⟨hab, hM'E habM'⟩
      · obtain ⟨a₁, b₁, hne₁, rfl, ha₁b₁⟩ := mem_toEdgeSym2Set.mp he₁
        obtain ⟨a₂, b₂, hne₂, rfl, ha₂b₂⟩ := mem_toEdgeSym2Set.mp he₂
        rcases ZFSet.mem_insert_iff.mp ha₁b₁ with h1 | h1 <;>
          rcases ZFSet.mem_insert_iff.mp ha₂b₂ with h2 | h2
        · exact hne (Sym2.eq_iff.mpr ((upair_eq_iff_ic.mp (h1.trans h2.symm)).imp
            (fun ⟨ha, hb⟩ ↦ ⟨Subtype.ext ha, Subtype.ext hb⟩)
            (fun ⟨ha, hb⟩ ↦ ⟨Subtype.ext ha, Subtype.ext hb⟩)))
        · rcases ZFSet.mem_insert_iff.mp (h1 ▸ mem_sym2_val_ic hw₁) with hw | hw
          · exact (havoid _ h2).1 (hw ▸ mem_sym2_val_ic hw₂)
          · exact (havoid _ h2).2 (ZFSet.mem_singleton.mp hw ▸ mem_sym2_val_ic hw₂)
        · rcases ZFSet.mem_insert_iff.mp (h2 ▸ mem_sym2_val_ic hw₂) with hw | hw
          · exact (havoid _ h1).1 (hw ▸ mem_sym2_val_ic hw₁)
          · exact (havoid _ h1).2 (ZFSet.mem_singleton.mp hw ▸ mem_sym2_val_ic hw₁)
        · exact Set.disjoint_left.mp
            (((SimpleGraph.isMatchingSet_iff _ _).mp hmat).2
              (mk_mem_toEdgeSym2Set_iff.mpr ⟨hne₁, h1⟩)
              (mk_mem_toEdgeSym2Set_iff.mpr ⟨hne₂, h2⟩) hne) hw₁ hw₂
    have heq := hmax M' (isZFMatching_iff.mpr ⟨hM'M, hM'E, hmat'⟩)
      (fun _ hz ↦ ZFSet.mem_insert_of_mem _ hz)
    exact hno x' hx'A (heq.symm ▸ ZFSet.mem_insert _ _)
  obtain ⟨x, hxA, hxM₀⟩ := hex
  refine ⟨x, ⟨hxA, hxM₀⟩, fun y ⟨hyA, hyM₀⟩ ↦ ?_⟩
  by_contra hyx
  have hxV : x ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩))
  have hyV : y ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hyA⟩))
  have hrx_ne : (⟨g4RPoint fam i, hrV⟩ : ↥(g4Verts fam)) ≠ ⟨x, hxV⟩ := fun h ↦
    g4RPoint_notMem_sUnion fam i
      ((show g4RPoint fam i = x from congrArg Subtype.val h) ▸
        ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩)
  have hry_ne : (⟨g4RPoint fam i, hrV⟩ : ↥(g4Verts fam)) ≠ ⟨y, hyV⟩ := fun h ↦
    g4RPoint_notMem_sUnion fam i
      ((show g4RPoint fam i = y from congrArg Subtype.val h) ▸
        ZFSet.mem_sUnion.mpr ⟨A, hAR, hyA⟩)
  have hdis := ((SimpleGraph.isMatchingSet_iff _ _).mp hmat).2
    (mk_mem_toEdgeSym2Set_iff.mpr ⟨hry_ne, hyM₀⟩)
    (mk_mem_toEdgeSym2Set_iff.mpr ⟨hrx_ne, hxM₀⟩)
    fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨heq, _⟩
      · exact hyx (congrArg Subtype.val heq)
      · exact hrx_ne heq
  exact Set.disjoint_left.mp hdis (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

/-- **Theorem 5.1, `(5) ⇒ (1)`** (unconditional via the sharp $2 \le |A_i|$ analysis on $G_4$):
if every infinite locally finite connected graph in `M` has a maximal matching in `M`, then
König's infinity lemma holds in `M`. -/
theorem konig_of_satisfiesILFCMaximalMatching (hM : M.IsZFModel)
    (h5 : SatisfiesILFCMaximalMatching M) : SatisfiesKonigRayChoice M := by
  rw [satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM,
    satisfiesCountableACFin_iff_forall_disjoint_omega_family hM]
  intro U fam hfamM hfam hne hfin hdisj
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨hVM, hEM, hG, hinf, hlf, hconn⟩ := g4_props hM hfamM hfam hne hfin hdisj
  obtain ⟨M₀, hM₀max⟩ := hasMaximalMatching_iff.mp
    (h5 (g4Verts fam) hVM (g4Edges M fam) hEM hG hinf hlf hconn)
  have hM₀M : M₀ ∈ M := (isZFMatching_iff.mp (isZFMaximalMatching_iff.mp hM₀max).1).1
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hUM : (zfRange fam).sUnion ∈ M := hrud.sUnion_mem hrfM
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hrud.empty_mem
  let R4 : ZFSet.{u} → ZFSet.{u} → Prop := fun i x ↦
    ∃ A ∈ zfRange fam, ZFSet.pair i A ∈ fam ∧ x ∈ A ∧
      ((∀ y ∈ A, y = x) ∨ ((∃ u ∈ A, ∃ v ∈ A, u ≠ v) ∧ ({g4RPoint fam i, x} : ZFSet.{u}) ∈ M₀))
  have hR4Def : ZFClass.IsDef M 2 (fun xs ↦
      ∃ A ∈ zfRange fam, ZFSet.pair (xs 1).1 A ∈ fam ∧ (xs 0).1 ∈ A ∧
        ((∀ y ∈ A, y = (xs 0).1) ∨ ((∃ u ∈ A, ∃ v ∈ A, u ≠ v) ∧
          ({ZFSet.pair (zfRange fam).sUnion (ZFSet.pair {∅} (xs 1).1),
            (xs 0).1} : ZFSet.{u}) ∈ M₀))) :=
    (dtConst hrfM).bex htr <|
      (((dtVar 2).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      ((dtVar 1).mem (dtVar 0)).and <|
      ((dtVar 0).ball htr ((dtVar 0).eq (dtVar 2))).or <|
        ((dtVar 0).bex htr <| (dtVar 1).bex htr <| ((dtVar 1).eq (dtVar 0)).not).and <|
          (((dtConst hUM).pair hM ((dtConst h1M).pair hM (dtVar 2))).upair hM
            (dtVar 1)).mem (dtConst hM₀M)
  have hR4 : ZFClass.IsDef M 2 (fun xs ↦ R4 (xs 1).1 (xs 0).1) :=
    hR4Def.congr fun _ ↦ by simp only [R4, g4RPoint_def]
  refine partial_choice_of_existsUnique_def_rel_ic hM hrud.omega_mem hfamM hR4 (fun i hi ↦ ?_)
    fun i hi A y hiA ⟨A', _, hiA', hyA', _⟩ ↦ (hfam.2 i hi).unique hiA' hiA ▸ hyA'
  obtain ⟨A, hiA, _⟩ := hfam.2 i hi
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  by_cases hmult : ∃ u ∈ A, ∃ v ∈ A, u ≠ v
  · obtain ⟨u, huA, v, hvA, huv⟩ := hmult
    have _ : Finite ↥A := hfin i hi A hiA
    have hinj : Function.Injective
        (fun k : Fin 2 ↦ if k = 0 then (⟨u, huA⟩ : ↥A) else ⟨v, hvA⟩) :=
      fun j₁ j₂ h ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact (huv (congrArg Subtype.val h)).elim
        · exact (huv (congrArg Subtype.val h).symm).elim
        · rfl
    have hcard2 : 2 ≤ Nat.card ↥A := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
    obtain ⟨x, ⟨hxA, hxM⟩, hxuniq⟩ :=
      g4_maximalMatching_unique_of_two_le_card hM hfamM hfam hdisj hi hiA hcard2 hM₀max
    refine ⟨x, ⟨ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩, A, hAR, hiA, hxA,
        .inr ⟨⟨u, huA, v, hvA, huv⟩, hxM⟩⟩,
      fun y ⟨_, A', _, hiA', hyA', hycase⟩ ↦ ?_⟩
    obtain rfl : A' = A := (hfam.2 i hi).unique hiA' hiA
    rcases hycase with hsing | ⟨_, hyM⟩
    · exact (huv ((hsing u huA).trans (hsing v hvA).symm)).elim
    · exact hxuniq y ⟨hyA', hyM⟩
  · push Not at hmult
    obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne i hi A hiA)
    refine ⟨x, ⟨ZFSet.mem_sUnion.mpr ⟨A, hAR, hxA⟩, A, hAR, hiA, hxA,
        .inl fun y hyA ↦ hmult y hyA x hxA⟩,
      fun y ⟨_, A', _, hiA', hyA', _⟩ ↦ ?_⟩
    obtain rfl : A' = A := (hfam.2 i hi).unique hiA' hiA
    exact hmult y hyA' x hxA

/-- **Theorem 5.1**: Over any transitive $\mathsf{ZF}$ model `M`, König's infinity lemma is
equivalent to each of: every infinite locally finite connected graph having an irreducible proper
coloring, a minimal dominating set, a minimal edge cover, or a maximal matching in `M`. -/
theorem theorem_5_1 (hM : M.IsZFModel) :
    [ SatisfiesKonigRayChoice M,
      SatisfiesILFCIrreducibleProperColoring M,
      SatisfiesILFCMinimalDominatingSet M,
      SatisfiesILFCMinimalEdgeCover M,
      SatisfiesILFCMaximalMatching M ].TFAE :=
  List.tfae_of_forall (b := SatisfiesKonigRayChoice M) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨konig_of_satisfiesILFCIrreducibleProperColoring hM,
        satisfiesILFCIrreducibleProperColoring_of_konig hM⟩
    · exact ⟨konig_of_satisfiesILFCMinimalDominatingSet hM,
        satisfiesILFCMinimalDominatingSet_of_konig hM⟩
    · exact ⟨konig_of_satisfiesILFCMinimalEdgeCover hM,
        satisfiesILFCMinimalEdgeCover_of_konig hM⟩
    · exact ⟨konig_of_satisfiesILFCMaximalMatching hM,
        satisfiesILFCMaximalMatching_of_konig hM⟩

/-- Equivalence bundle formulation of **Theorem 5.1** over a transitive $\mathsf{ZF}$ model
`M`. -/
theorem theorem_5_1_iff (hM : M.IsZFModel) :
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCIrreducibleProperColoring M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCMinimalDominatingSet M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCMinimalEdgeCover M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCMaximalMatching M) :=
  ⟨(theorem_5_1 hM).out 1 2, (theorem_5_1 hM).out 1 3,
    (theorem_5_1 hM).out 1 4, (theorem_5_1 hM).out 1 5⟩

/-! ### 7. Concrete Universe and Von Neumann Stage Separation Witnesses -/

private lemma mem_vonNeumann_succ_ic {S : ZFSet.{u}} {o : Ordinal.{u}}
    (h : ∀ z ∈ S, z ∈ ZFSet.vonNeumann o) : S ∈ ZFSet.vonNeumann (Order.succ o) :=
  ZFSet.mem_vonNeumann.mpr ((ZFSet.subset_vonNeumann.mp h).trans_lt (Order.lt_succ o))

private lemma mem_vonNeumann_mono_ic {z : ZFSet.{u}} {o₁ o₂ : Ordinal.{u}} (ho : o₁ ≤ o₂)
    (hz : z ∈ ZFSet.vonNeumann o₁) : z ∈ ZFSet.vonNeumann o₂ :=
  ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp hz).trans_le ho)

/-- Concrete model witness: `(Set.univ : ZFClass.{u})` is a transitive $\mathsf{ZF}$ model
satisfying König's infinity lemma, $\mathsf{AC}_{\mathrm{fin}}^\omega$, and all four irreducible
proper coloring, minimal dominating, minimal edge cover, and maximal matching principles on
infinite locally finite connected graphs. -/
theorem exists_isZFModel_satisfiesKonigRayChoice_and_ilfc_principles :
    ∃ M : ZFClass.{u}, M.IsZFModel ∧ SatisfiesCountableACFin M ∧ SatisfiesKonigRayChoice M ∧
      SatisfiesILFCIrreducibleProperColoring M ∧ SatisfiesILFCMinimalDominatingSet M ∧
      SatisfiesILFCMinimalEdgeCover M ∧ SatisfiesILFCMaximalMatching M := by
  have hM : ZFClass.IsZFModel (Set.univ : ZFClass.{u}) := ZFClass.isZFModel_univ
  have hcac : SatisfiesCountableACFin (Set.univ : ZFClass.{u}) := by
    rw [satisfiesCountableACFin_iff]; intro x _ _ h0x _; classical
    let pick : ↥x → ZFSet.{u} := fun a ↦
      Classical.choose ((ZFSet.eq_empty_or_nonempty a.1).resolve_left fun h ↦ h0x (h ▸ a.2))
    have hpick : ∀ a : ↥x, pick a ∈ a.1 := fun a ↦
      Classical.choose_spec ((ZFSet.eq_empty_or_nonempty a.1).resolve_left fun h ↦ h0x (h ▸ a.2))
    let c : ZFSet.{u} := (x.prod x.sUnion).sep fun p ↦ ∃ a : ↥x, p = ZFSet.pair a.1 (pick a)
    refine hasChoiceFunc_iff.mpr ⟨c, Set.mem_univ c, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩,
      fun a _ y hy ↦ ?_⟩
    · refine ⟨pick ⟨a, ha⟩, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨ha, ZFSet.mem_sUnion.mpr ⟨a, ha, hpick ⟨a, ha⟩⟩⟩, ⟨a, ha⟩, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, a', hp⟩ := ZFSet.mem_sep.mp hy; obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hp
      exact congrArg pick (Subtype.ext h1.symm)
    · obtain ⟨_, a', hp⟩ := ZFSet.mem_sep.mp hy; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      exact hpick a'
  have hK : SatisfiesKonigRayChoice (Set.univ : ZFClass.{u}) :=
    (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr hcac
  obtain ⟨h12, h13, h14, h15⟩ := theorem_5_1_iff hM
  exact ⟨Set.univ, hM, hcac, hK, h12.mp hK, h13.mp hK, h14.mp hK, h15.mp hK⟩

/-- Supertransitive Comprehension stage witness `(ZFSet.vonNeumann (Order.succ^[4] 0))` showing
that `SatisfiesAC2`, `SatisfiesACFin`, and `ZFClass.SatisfiesChoice` are non-trivial predicates on
`ZFClass.{u}` that fail when Kuratowski choice-function graphs exceed the stage rank. -/
theorem not_satisfiesAC2_vonNeumann_four :
    let M : ZFClass.{u} := (ZFSet.vonNeumann (Order.succ^[4] (0 : Ordinal.{u})) : ZFClass.{u})
    ZFClass.IsSupertransitive M ∧ ZFClass.SatisfiesComprehension M ∧
      ¬ SatisfiesAC2 M ∧ ¬ SatisfiesACFin M ∧ ¬ ZFClass.SatisfiesChoice M := by
  let o1 : Ordinal.{u} := Order.succ 0
  let o2 : Ordinal.{u} := Order.succ o1
  let o3 : Ordinal.{u} := Order.succ o2
  let o4 : Ordinal.{u} := Order.succ o3
  let M : ZFClass.{u} := (ZFSet.vonNeumann o4 : ZFClass.{u})
  let s0 : ZFSet.{u} := {∅}
  let p01 : ZFSet.{u} := {∅, s0}
  let fam01 : ZFSet.{u} := {p01}
  have h0_1 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann o1 :=
    mem_vonNeumann_succ_ic fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim
  have hs0_2 : s0 ∈ ZFSet.vonNeumann o2 :=
    mem_vonNeumann_succ_ic fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ h0_1
  have hp01_3 : p01 ∈ ZFSet.vonNeumann o3 := mem_vonNeumann_succ_ic fun _ hz ↦
    (ZFSet.mem_insert_iff.mp hz).elim
      (fun h ↦ h ▸ mem_vonNeumann_mono_ic (Order.le_succ o1) h0_1)
      (fun h ↦ ZFSet.mem_singleton.mp h ▸ hs0_2)
  have hfam_M : fam01 ∈ M := mem_vonNeumann_succ_ic fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ hp01_3
  have hnoChoice : ¬ HasChoiceFunc M fam01 := fun hc ↦ by
    obtain ⟨c, hcM, hfn, _⟩ := hasChoiceFunc_iff.mp hc
    obtain ⟨y, hpy, _⟩ := hfn.2 p01 (ZFSet.mem_singleton.mpr rfl)
    have hr1 : o1 ≤ s0.rank := Order.succ_le_of_lt (ZFSet.rank_empty ▸ ZFSet.rank_lt_of_mem
      (ZFSet.mem_singleton.mpr rfl : (∅ : ZFSet.{u}) ∈ s0))
    have hr2 : o2 ≤ p01.rank := Order.succ_le_of_lt (hr1.trans_lt (ZFSet.rank_lt_of_mem
      (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl) : s0 ∈ p01)))
    have hr3 : o3 ≤ fam01.rank := Order.succ_le_of_lt (hr2.trans_lt (ZFSet.rank_lt_of_mem
      (ZFSet.mem_singleton.mpr rfl : p01 ∈ fam01)))
    have hr4 : o4 ≤ (ZFSet.pair p01 y).rank := Order.succ_le_of_lt (hr3.trans_lt
      (ZFSet.rank_lt_of_mem (show fam01 ∈ ZFSet.pair p01 y from ZFSet.mem_insert _ _)))
    exact (hr4.trans_lt (ZFSet.rank_lt_of_mem hpy)).not_gt (ZFSet.mem_vonNeumann.mp hcM)
  have h0ne : (∅ : ZFSet.{u}) ≠ s0 := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ s0 := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm
  have h0not : (∅ : ZFSet.{u}) ∉ fam01 := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ p01 := ZFSet.mem_insert _ _
    rw [← ZFSet.mem_singleton.mp h] at hm; exact ZFSet.notMem_empty ∅ hm
  refine ⟨ZFClass.isSupertransitive_vonNeumann o4, ZFClass.satisfiesComprehension_vonNeumann o4,
    fun h ↦ hnoChoice (satisfiesAC2_iff.mp h fam01 hfam_M fun a ha ↦
      ⟨∅, s0, h0ne, ZFSet.mem_singleton.mp ha⟩),
    fun h ↦ hnoChoice (satisfiesACFin_iff.mp h fam01 hfam_M h0not fun a ha ↦ by
      obtain rfl := ZFSet.mem_singleton.mp ha
      refine Finite.of_surjective (fun b : Bool ↦ (⟨if b then ∅ else s0,
          Bool.casesOn b (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
            (ZFSet.mem_insert _ _)⟩ : ↥p01)) fun ⟨z, hz⟩ ↦ ?_
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨true, rfl⟩
      · exact ⟨false, Subtype.ext (ZFSet.mem_singleton.mp hz').symm⟩),
    fun h ↦ hnoChoice (satisfiesChoice_iff_forall_hasChoiceFunc.mp h fam01 hfam_M h0not)⟩

/-- Supertransitive Comprehension stage witness `(ZFSet.vonNeumann (Order.succ^[5] ω.rank))`
containing `ZFSet.omega` and an infinite locally finite connected spine graph whose rays all have
rank at least `Order.succ^[5] ω.rank`, refuting `SatisfiesKonigRayChoice`. -/
theorem not_satisfiesKonigRayChoice_vonNeumann_omega_succ_five :
    let M : ZFClass.{u} := (ZFSet.vonNeumann (Order.succ^[5] ZFSet.omega.{u}.rank) : ZFClass.{u})
    ZFClass.IsSupertransitive M ∧ ZFClass.SatisfiesComprehension M ∧ ZFSet.omega ∈ M ∧
      ¬ SatisfiesKonigRayChoice M := by
  let o0 : Ordinal.{u} := ZFSet.omega.{u}.rank
  let o1 := Order.succ o0; let o2 := Order.succ o1
  let o3 := Order.succ o2; let o4 := Order.succ o3; let o5 := Order.succ o4
  let M : ZFClass.{u} := (ZFSet.vonNeumann o5 : ZFClass.{u})
  have hle12 : o1 ≤ o2 := Order.le_succ o1
  have hle23 : o2 ≤ o3 := Order.le_succ o2
  have hle34 : o3 ≤ o4 := Order.le_succ o3
  have hle45 : o4 ≤ o5 := Order.le_succ o4
  have hω_1 : ZFSet.omega.{u} ∈ ZFSet.vonNeumann o1 :=
    ZFSet.mem_vonNeumann.mpr (Order.lt_succ o0)
  have hω_M : ZFSet.omega.{u} ∈ M :=
    mem_vonNeumann_mono_ic (((hle12.trans hle23).trans hle34).trans hle45) hω_1
  let v : ℕ → ZFSet.{u} := fun k ↦ ZFSet.pair ZFSet.omega.{u} (natZF_ic k)
  have hv_inj : Function.Injective v := fun _ _ h ↦ natZF_ic_injective (ZFSet.pair_injective h).2
  have hv_3 : ∀ k : ℕ, v k ∈ ZFSet.vonNeumann o3 := fun k ↦ by
    have hk_1 : natZF_ic.{u} k ∈ ZFSet.vonNeumann o1 := ZFSet.mem_vonNeumann.mpr
      ((ZFSet.rank_lt_of_mem (natZF_ic_mem_omega k)).trans (Order.lt_succ o0))
    have hs1 : ({ZFSet.omega.{u}} : ZFSet.{u}) ∈ ZFSet.vonNeumann o2 :=
      mem_vonNeumann_succ_ic fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ hω_1
    have hs2 : ({ZFSet.omega.{u}, natZF_ic k} : ZFSet.{u}) ∈ ZFSet.vonNeumann o2 :=
      mem_vonNeumann_succ_ic fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
        (· ▸ hω_1) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hk_1)
    exact mem_vonNeumann_succ_ic fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
      (· ▸ hs1) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hs2)
  let V' : ZFSet.{u} := ZFSet.range v
  let E' : ZFSet.{u} := ZFSet.range fun k : ℕ ↦ ({v k, v (k + 1)} : ZFSet.{u})
  have hV'_M : V' ∈ M := mem_vonNeumann_mono_ic hle45 (mem_vonNeumann_succ_ic fun _ hz ↦ by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hz; exact hv_3 k)
  have hE'_M : E' ∈ M := mem_vonNeumann_succ_ic fun _ he ↦ by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp he
    exact mem_vonNeumann_succ_ic fun _ hz ↦ (ZFSet.mem_insert_iff.mp hz).elim
      (· ▸ hv_3 k) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv_3 (k + 1))
  have hG : IsZFGraph V' E' := isZFGraph_iff.mpr fun _ he ↦ by
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨v k, ZFSet.mem_range.mpr ⟨k, rfl⟩, v (k + 1), ZFSet.mem_range.mpr ⟨k + 1, rfl⟩,
      fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (hv_inj h), rfl⟩
  have hinf : IsZFInfinite V' := isZFInfinite_iff.mpr
    (Infinite.of_injective (fun k : ℕ ↦ (⟨v k, ZFSet.mem_range.mpr ⟨k, rfl⟩⟩ : ↥V'))
      fun _ _ h ↦ hv_inj (congrArg Subtype.val h))
  have hlf : IsZFLocallyFinite V' E' := isZFLocallyFinite_iff.mpr fun u ↦ by
    have hnbr_ex : ∃ k : ℕ, u.1 = v k := by
      obtain ⟨k, hk⟩ := ZFSet.mem_range.mp u.2; exact ⟨k, hk.symm⟩
    classical
    let k := Classical.choose hnbr_ex
    have huk : u.1 = v k := Classical.choose_spec hnbr_ex
    refine Finite.of_injective (f := fun w : (zfSimpleGraph V' E').neighborSet u ↦
        (⟨if w.1.1 = v (k + 1) then 0 else 1, by split_ifs <;> omega⟩ : Fin 2)) fun w₁ w₂ h ↦ ?_
    have hnbr : ∀ w : (zfSimpleGraph V' E').neighborSet u,
        w.1.1 = v (k + 1) ∨ w.1.1 = v (k - 1) := fun w ↦ by
      obtain ⟨_, he⟩ := zfSimpleGraph_adj.mp w.2
      obtain ⟨m, hm⟩ := ZFSet.mem_range.mp he
      rcases upair_eq_iff_ic.mp hm.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hk_eq : k = m := hv_inj (huk.symm.trans h1)
        exact Or.inl (by rw [h2, hk_eq])
      · have hk_eq : k = m + 1 := hv_inj (huk.symm.trans h1)
        exact Or.inr (by rw [h2, hk_eq]; rfl)
    rcases hnbr w₁ with h1 | h1 <;> rcases hnbr w₂ with h2 | h2
    · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
    · have hk1 : v (k - 1) ≠ v (k + 1) := fun e ↦ by have := hv_inj e; omega
      simp [h1, h2, hk1] at h
    · have hk1 : v (k - 1) ≠ v (k + 1) := fun e ↦ by have := hv_inj e; omega
      simp [h1, h2, hk1] at h
    · exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
  have hconn : IsZFConnected V' E' := by
    let v0 : ↥V' := ⟨v 0, ZFSet.mem_range.mpr ⟨0, rfl⟩⟩
    have hreach_k : ∀ k : ℕ,
        (zfSimpleGraph V' E').Reachable ⟨v k, ZFSet.mem_range.mpr ⟨k, rfl⟩⟩ v0 := fun k ↦ by
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hadj : (zfSimpleGraph V' E').Adj ⟨v (k + 1), ZFSet.mem_range.mpr ⟨k + 1, rfl⟩⟩
            ⟨v k, ZFSet.mem_range.mpr ⟨k, rfl⟩⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ Nat.succ_ne_self k (hv_inj (congrArg Subtype.val h)),
            upair_comm_ic _ _ ▸ ZFSet.mem_range.mpr ⟨k, rfl⟩⟩
        exact hadj.reachable.trans ih
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨v0⟩⟩
    obtain ⟨ka, ha⟩ := ZFSet.mem_range.mp a.2; obtain ⟨kb, hb⟩ := ZFSet.mem_range.mp b.2
    have ha' : a = ⟨v ka, ZFSet.mem_range.mpr ⟨ka, rfl⟩⟩ := Subtype.ext ha.symm
    have hb' : b = ⟨v kb, ZFSet.mem_range.mpr ⟨kb, rfl⟩⟩ := Subtype.ext hb.symm
    rw [ha', hb']; exact (hreach_k ka).trans (hreach_k kb).symm
  refine ⟨ZFClass.isSupertransitive_vonNeumann o5, ZFClass.satisfiesComprehension_vonNeumann o5,
    hω_M, fun hK ↦ ?_⟩
  obtain ⟨r, _, hfM⟩ := hasZFRay_iff.mp
    (satisfiesKonigRayChoice_iff.mp hK V' hV'_M E' hE'_M hG hinf hlf hconn)
  obtain ⟨k, hvk⟩ := ZFSet.mem_range.mp (r 0).2
  have h0y : ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet (v k) ∈
      ZFSet.iUnion (fun n : ℕ ↦ {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}) :=
    hvk ▸ ZFSet.mem_iUnion.mpr ⟨0, ZFSet.mem_singleton.mpr rfl⟩
  have hr1 : o1 ≤ ({ZFSet.omega.{u}} : ZFSet.{u}).rank := Order.succ_le_of_lt
    (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl : ZFSet.omega.{u} ∈ {ZFSet.omega.{u}}))
  have hr2 : o2 ≤ (v k).rank := Order.succ_le_of_lt (hr1.trans_lt
    (ZFSet.rank_lt_of_mem (ZFSet.mem_insert _ _ : ({ZFSet.omega.{u}} : ZFSet.{u}) ∈ v k)))
  have hr3 : o3 ≤ ({((0 : ℕ) : Ordinal.{u}).toZFSet, v k} : ZFSet.{u}).rank :=
    Order.succ_le_of_lt (hr2.trans_lt
      (ZFSet.rank_lt_of_mem (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))))
  have hr4 : o4 ≤ (ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet (v k)).rank :=
    Order.succ_le_of_lt (hr3.trans_lt
      (ZFSet.rank_lt_of_mem (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))))
  have hr5 : o5 ≤ (ZFSet.iUnion fun n : ℕ ↦
      {ZFSet.pair (n : Ordinal.{u}).toZFSet (r n).1}).rank :=
    Order.succ_le_of_lt (hr4.trans_lt (ZFSet.rank_lt_of_mem h0y))
  exact hr5.not_gt (ZFSet.mem_vonNeumann.mp hfM)

attribute [nolint defsWithUnderscore]
  SatisfiesILFCIrreducibleProperColoring SatisfiesILFCMinimalDominatingSet
  SatisfiesILFCMinimalEdgeCover SatisfiesILFCMaximalMatching

end Papers.arxiv_2309_06116

