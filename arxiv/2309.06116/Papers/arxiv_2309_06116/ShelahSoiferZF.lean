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

public import Papers.arxiv_2309_06116.HerrlichRhineghostZF
public import Papers.arxiv_2309_06116.ShelahSoifer
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Papers.arxiv_2309_06116.WellOrderedGraphs

/-!
# Section 3: Shelah–Soifer Graph Two-Colorability under $\mathsf{AC}_2$, Domination, and Measure

Formalizes the $\mathsf{ZF}$ properties of the relativized Shelah–Soifer graph
`(realsZF M, shelahSoiferEdgesZF M)` inside an arbitrary transitive $\mathsf{ZF}$ model `M` from
Section 3 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings,
proper colorings, and covering properties without the Axiom of Choice"* (`arXiv:2309.06116`),
proved under standard Lean axioms:

1. Two-step even/odd walk component parity classes `EvenWalk` and `OddWalk`, their first-order
   definability and membership in `M`, disjointness via `even_length_walk_self_shelahSoiferGraph`,
   and two-coloring under `SatisfiesAC2 M` (`shelahSoiferZF_two_colorable_of_ac2`).
2. Maximality of each color class of a two-coloring in any graph without isolated vertices
   (`isZFMaximalIndepSet_colorFiber_of_twoColoring`,
   `shelahSoiferZF_colorFiber_isZFMaximalIndepSet`),
   yielding a minimal dominating set of the Shelah–Soifer graph in `M` under `SatisfiesAC2 M`
   (`shelahSoiferZF_hasMinimalDominatingSet`).
3. Non-measurability or measure zero for every independent set of `(realsZF M,
   shelahSoiferEdgesZF M)` both internally in `M`
   (`shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero`,
   `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_outerMeasure_zero_of_lt_top`) and on the
   ambient trace `{x : ℝ | realToZFSet x ∈ S}`
   (`shelahSoiferZF_indepSet_not_nullMeasurable_or_volume_zero`,
   `shelahSoiferZF_indepSet_not_measurableSet_or_volume_zero`).
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {V E f i : ZFSet.{u}}

/-! ### 0. Internal Definable-Term and Ordinal Helpers -/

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

private lemma IsDefTerm.upair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDefTerm M k t₁) (ht₂ : IsDefTerm M k t₂) :
    IsDefTerm M k (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_comp_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hu⟩ ↦ h1 ▸ h2 ▸ hu⟩⟩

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

private lemma IsDefTerm.bex (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t)
    {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((isDefTerm_var 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma IsDefTerm.ball (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDefTerm M k t)
    {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((isDefTerm_var 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_comp_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma sep_mem_of_isDef (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private noncomputable def natOrdZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private lemma natOrdZF_zero : natOrdZF.{u} 0 = ∅ := Ordinal.toZFSet_zero

private lemma natOrdZF_succ (n : ℕ) :
    natOrdZF.{u} (n + 1) = insert (natOrdZF n) (natOrdZF n) := by
  simp [natOrdZF, Nat.cast_add, Nat.cast_one]

private lemma natOrdZF_one : natOrdZF.{u} 1 = {∅} := by
  rw [natOrdZF_succ 0, natOrdZF_zero]; ext z; simp

private lemma natOrdZF_injective : Function.Injective natOrdZF.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma mem_natOrdZF_iff {m n : ℕ} : natOrdZF.{u} m ∈ natOrdZF.{u} n ↔ m < n := by
  rw [natOrdZF, natOrdZF, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

private lemma mem_natOrdZF_iff_exists {x : ZFSet.{u}} {n : ℕ} :
    x ∈ natOrdZF.{u} n ↔ ∃ i < n, x = natOrdZF i := by
  rw [natOrdZF, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨β, hβ, hEq⟩ ↦ ?_, fun ⟨i, hi, hEq⟩ ↦ ⟨i, by exact_mod_cast hi, hEq.symm⟩⟩
  have hlt : β < ((n : ℕ) : Ordinal.{u}) := by exact_mod_cast hβ
  obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.mp (lt_trans hlt (Ordinal.lt_omega0.mpr ⟨n, rfl⟩))
  exact ⟨i, by exact_mod_cast hlt, hEq.symm⟩

private lemma mem_omega_iff_exists_natOrdZF {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = natOrdZF n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨β, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

private lemma mem_two_toZFSet_iff {x : ZFSet.{u}} :
    x ∈ (2 : Ordinal.{u}).toZFSet ↔ x = ∅ ∨ x = {∅} := by
  have h2 : (2 : Ordinal.{u}).toZFSet = insert ({∅} : ZFSet.{u}) {∅} := by
    have h2' := natOrdZF_succ.{u} 1; rwa [natOrdZF_one] at h2'
  rw [h2, ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_comm]

private lemma empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ {∅} :=
  fun h ↦ by simpa using ZFSet.ext_iff.mp h ∅

private lemma empty_mem_two_toZFSet : (∅ : ZFSet.{u}) ∈ (2 : Ordinal.{u}).toZFSet :=
  mem_two_toZFSet_iff.mpr (Or.inl rfl)

private lemma singleton_empty_mem_two_toZFSet : ({∅} : ZFSet.{u}) ∈ (2 : Ordinal.{u}).toZFSet :=
  mem_two_toZFSet_iff.mpr (Or.inr rfl)

private lemma upair_comm_local (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]

private lemma upair_eq_iff_local {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm_local _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp

private lemma endpoints_of_mem_shelahSoiferEdgesZF {a b : ZFSet.{u}}
    (h : ({a, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) :
    a ∈ realsZF M ∧ b ∈ realsZF M ∧ a ≠ b := by
  obtain ⟨u, hu, v, hv, hne, heq⟩ := isZFGraph_iff.mp (isZFGraph_shelahSoifer M) _ h
  rcases upair_eq_iff_local.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, hne⟩
  · exact ⟨hv, hu, hne.symm⟩

private lemma odd_walk_split {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v), Odd w.length →
      ∃ z, G.Adj v z ∧ ∃ w' : G.Walk u z, Even w'.length
  | _, _, w, hodd => by
    have hodd' : Odd w.reverse.length := by simpa using hodd
    generalize hw : w.reverse = wr at hodd'
    cases wr with
    | nil => simp at hodd'
    | cons hadj p =>
      rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one] at hodd'
      exact ⟨_, hadj, p.reverse, by simpa using hodd'⟩

/-! ### 1. Even- and Odd-Length Walk Equivalence and Component Parts in `M` -/

/-- Even-length walk relation between `u` and `v` inside the relativized Shelah–Soifer graph
`(realsZF M, shelahSoiferEdgesZF M)`, coded via a finite sequence of two-step hops `s ∈ M`. -/
def EvenWalk (M : ZFClass.{u}) (u v : ZFSet.{u}) : Prop :=
  ∃ k ∈ ZFSet.omega.{u}, ∃ s ∈ M,
    ZFSet.IsFunc (insert k k) (realsZF M) s ∧
    ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
    ∀ m ∈ k, ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
      ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s →
      ∃ z ∈ realsZF M,
        ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
        ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M

/-- Unfolding equality for `EvenWalk`. -/
theorem evenWalk_def (M : ZFClass.{u}) (u v : ZFSet.{u}) :
    EvenWalk M u v =
      (∃ k ∈ ZFSet.omega.{u}, ∃ s ∈ M,
        ZFSet.IsFunc (insert k k) (realsZF M) s ∧
        ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
        ∀ m ∈ k, ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
          ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s →
          ∃ z ∈ realsZF M,
            ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
            ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) := by rfl

/-- Characterization of `EvenWalk`. -/
@[grind =] theorem evenWalk_iff {M : ZFClass.{u}} {u v : ZFSet.{u}} :
    EvenWalk M u v ↔
      ∃ k ∈ ZFSet.omega.{u}, ∃ s ∈ M,
        ZFSet.IsFunc (insert k k) (realsZF M) s ∧
        ZFSet.pair ∅ u ∈ s ∧ ZFSet.pair k v ∈ s ∧
        ∀ m ∈ k, ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
          ZFSet.pair m a ∈ s → ZFSet.pair (insert m m) b ∈ s →
          ∃ z ∈ realsZF M,
            ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
            ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M := by rfl

/-- Odd-length walk relation between `u` and `v` inside the relativized Shelah–Soifer graph
`(realsZF M, shelahSoiferEdgesZF M)`. -/
def OddWalk (M : ZFClass.{u}) (u v : ZFSet.{u}) : Prop :=
  ∃ z ∈ realsZF M, ({v, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧ EvenWalk M u z

/-- Unfolding equality for `OddWalk`. -/
theorem oddWalk_def (M : ZFClass.{u}) (u v : ZFSet.{u}) :
    OddWalk M u v =
      (∃ z ∈ realsZF M,
        ({v, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧ EvenWalk M u z) := by rfl

/-- Characterization of `OddWalk`. -/
@[grind =] theorem oddWalk_iff {M : ZFClass.{u}} {u v : ZFSet.{u}} :
    OddWalk M u v ↔
      ∃ z ∈ realsZF M,
        ({v, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧ EvenWalk M u z := by rfl

private lemma evenWalk_isDef (hM : M.IsZFModel) :
    ZFClass.IsDef M 2 (fun xs ↦ EvenWalk M (xs 1).1 (xs 0).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hωM := hrud.omega_mem; have h0M := hrud.empty_mem
  have hrM := realsZF_mem hM; have heM := shelahSoiferEdgesZF_mem hM
  have hstep : ZFClass.IsDef M 4 (fun xs ↦ ∀ m ∈ (xs 1).1, ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
      ZFSet.pair m a ∈ (xs 0).1 → ZFSet.pair (insert m m) b ∈ (xs 0).1 →
      ∃ z ∈ realsZF M, ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
        ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) :=
    (isDefTerm_var 1).ball htr (P := fun xs m ↦ ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
        ZFSet.pair m a ∈ (xs 0).1 → ZFSet.pair (insert m m) b ∈ (xs 0).1 →
        ∃ z ∈ realsZF M, ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
          ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) <|
      (isDefTerm_const hrM).ball htr (P := fun ys a ↦ ∀ b ∈ realsZF M,
          ZFSet.pair (ys 0).1 a ∈ (ys 1).1 →
          ZFSet.pair (insert (ys 0).1 (ys 0).1) b ∈ (ys 1).1 →
          ∃ z ∈ realsZF M, ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
            ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) <|
        (isDefTerm_const hrM).ball htr (P := fun zs b ↦
            ZFSet.pair (zs 1).1 (zs 0).1 ∈ (zs 2).1 →
            ZFSet.pair (insert (zs 1).1 (zs 1).1) b ∈ (zs 2).1 →
            ∃ z ∈ realsZF M, ({(zs 0).1, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
              ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) <|
          (((isDefTerm_var 2).pair hM (isDefTerm_var 1)).mem (isDefTerm_var 3)).imp <|
            ((((isDefTerm_var 2).succ hM).pair hM (isDefTerm_var 0)).mem
              (isDefTerm_var 3)).imp <|
              (isDefTerm_const hrM).bex htr <|
                (((isDefTerm_var 2).upair hM (isDefTerm_var 0)).mem
                  (isDefTerm_const heM)).and <|
                  (((isDefTerm_var 0).upair hM (isDefTerm_var 1)).mem (isDefTerm_const heM))
  have hbody : ZFClass.IsDef M 4 (fun xs ↦
      ZFSet.IsFunc (insert (xs 1).1 (xs 1).1) (realsZF M) (xs 0).1 ∧
      ZFSet.pair ∅ (xs 3).1 ∈ (xs 0).1 ∧ ZFSet.pair (xs 1).1 (xs 2).1 ∈ (xs 0).1 ∧
      ∀ m ∈ (xs 1).1, ∀ a ∈ realsZF M, ∀ b ∈ realsZF M,
        ZFSet.pair m a ∈ (xs 0).1 → ZFSet.pair (insert m m) b ∈ (xs 0).1 →
        ∃ z ∈ realsZF M, ({a, z} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ∧
          ({z, b} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M) :=
    (((isDefTerm_var 1).succ hM).isFunc hM (isDefTerm_const hrM) (isDefTerm_var 0)).and <|
      (((isDefTerm_const h0M).pair hM (isDefTerm_var 3)).mem (isDefTerm_var 0)).and <|
        (((isDefTerm_var 1).pair hM (isDefTerm_var 2)).mem (isDefTerm_var 0)).and hstep
  exact (isDefTerm_const hωM).bex htr <|
    ((ZFClass.IsDef.ex hbody).congr fun _ ↦
      ⟨fun ⟨s, hsM, hs⟩ ↦ ⟨⟨s, hsM⟩, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, hs⟩⟩)

private lemma oddWalk_isDef (hM : M.IsZFModel) :
    ZFClass.IsDef M 2 (fun xs ↦ OddWalk M (xs 1).1 (xs 0).1) :=
  (isDefTerm_const (realsZF_mem hM)).bex hM.isTransitiveClass <|
    (((isDefTerm_var 1).upair hM (isDefTerm_var 0)).mem
      (isDefTerm_const (shelahSoiferEdgesZF_mem hM))).and
      ((evenWalk_isDef hM).relabel ![0, 2])

private noncomputable def evenPart (M : ZFClass.{u}) (u : ZFSet.{u}) : ZFSet.{u} :=
  (realsZF M).sep (EvenWalk M u)

private noncomputable def oddPart (M : ZFClass.{u}) (u : ZFSet.{u}) : ZFSet.{u} :=
  (realsZF M).sep (OddWalk M u)

private lemma mem_evenPart_iff {u v : ZFSet.{u}} :
    v ∈ evenPart M u ↔ v ∈ realsZF M ∧ EvenWalk M u v := ZFSet.mem_sep

private lemma mem_oddPart_iff {u v : ZFSet.{u}} :
    v ∈ oddPart M u ↔ v ∈ realsZF M ∧ OddWalk M u v := ZFSet.mem_sep

private lemma evenPart_mem (hM : M.IsZFModel) {u : ZFSet.{u}} (hu : u ∈ M) :
    evenPart M u ∈ M :=
  hM.sep_mem_param (n := 1) (P := fun ps v ↦ EvenWalk M (ps 0).1 v)
    (realsZF_mem hM) (evenWalk_isDef hM) ![⟨u, hu⟩]

private lemma oddPart_mem (hM : M.IsZFModel) {u : ZFSet.{u}} (hu : u ∈ M) :
    oddPart M u ∈ M :=
  hM.sep_mem_param (n := 1) (P := fun ps v ↦ OddWalk M (ps 0).1 v)
    (realsZF_mem hM) (oddWalk_isDef hM) ![⟨u, hu⟩]

private lemma isDefTerm_evenPart (hM : M.IsZFModel) :
    IsDefTerm M 1 (fun xs ↦ evenPart M (xs 0).1) :=
  ⟨fun xs ↦ evenPart_mem hM (xs 0).2,
    (hM.isDef_eq_sep (n := 1) (P := fun ps v ↦ EvenWalk M (ps 0).1 v)
      (realsZF_mem hM) (evenWalk_isDef hM)).congr fun _ ↦ Iff.rfl⟩

private lemma isDefTerm_oddPart (hM : M.IsZFModel) :
    IsDefTerm M 1 (fun xs ↦ oddPart M (xs 0).1) :=
  ⟨fun xs ↦ oddPart_mem hM (xs 0).2,
    (hM.isDef_eq_sep (n := 1) (P := fun ps v ↦ OddWalk M (ps 0).1 v)
      (realsZF_mem hM) (oddWalk_isDef hM)).congr fun _ ↦ Iff.rfl⟩

private lemma evenWalk_endpoints {u v : ZFSet.{u}} (h : EvenWalk M u v) :
    u ∈ realsZF M ∧ v ∈ realsZF M := by
  obtain ⟨_, _, s, _, hs, h0, hk, _⟩ := evenWalk_iff.mp h
  exact ⟨(ZFSet.pair_mem_prod.mp (hs.1 h0)).2, (ZFSet.pair_mem_prod.mp (hs.1 hk)).2⟩

private lemma oddWalk_endpoints {u v : ZFSet.{u}} (h : OddWalk M u v) :
    u ∈ realsZF M ∧ v ∈ realsZF M := by
  obtain ⟨_, _, he, heven⟩ := oddWalk_iff.mp h
  exact ⟨(evenWalk_endpoints heven).1, (endpoints_of_mem_shelahSoiferEdgesZF he).1⟩

/-- Bridge between `EvenWalk M u.1 v.1` and existence of an even-length walk in the
relativized Shelah–Soifer `SimpleGraph`. -/
theorem evenWalk_iff_exists_even_walk (hrud : M.IsRudimentaryClosed) {u v : ↥(realsZF M)} :
    EvenWalk M u.1 v.1 ↔
      ∃ w : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Walk u v, Even w.length := by
  refine ⟨fun hev ↦ ?_, fun ⟨w, heven⟩ ↦ ?_⟩
  · obtain ⟨k, hkω, s, _, hs, h0, hk, hhop⟩ := evenWalk_iff.mp hev
    obtain ⟨n, rfl⟩ := mem_omega_iff_exists_natOrdZF.mp hkω
    have hind : ∀ m ≤ n, ∀ x, ZFSet.pair (natOrdZF m) x ∈ s →
        ∃ (hx : x ∈ realsZF M)
          (w : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Walk u ⟨x, hx⟩),
          Even w.length := fun m ↦ by
      induction m with
      | zero =>
        intro _ x hx
        rw [natOrdZF_zero] at hx
        have h0dom : (∅ : ZFSet.{u}) ∈ insert (natOrdZF n) (natOrdZF n) := by
          rw [← natOrdZF_zero, ← natOrdZF_succ n]
          exact mem_natOrdZF_iff.mpr (Nat.zero_lt_succ n)
        have hxEq : x = u.1 := (hs.2 ∅ h0dom).unique hx h0
        subst hxEq
        exact ⟨u.2, SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩
      | succ m ih =>
        intro hmn x hx
        have hmk : natOrdZF.{u} m ∈ natOrdZF n := mem_natOrdZF_iff.mpr (Nat.lt_of_succ_le hmn)
        have hmin : natOrdZF.{u} m ∈ insert (natOrdZF n) (natOrdZF n) := by
          rw [← natOrdZF_succ n]; exact mem_natOrdZF_iff.mpr (by omega)
        obtain ⟨a, ha, _⟩ := hs.2 _ hmin
        have haR : a ∈ realsZF M := (ZFSet.pair_mem_prod.mp (hs.1 ha)).2
        have hxR : x ∈ realsZF M := (ZFSet.pair_mem_prod.mp (hs.1 hx)).2
        obtain ⟨ha', w₀, hw₀⟩ := ih (Nat.le_of_succ_le hmn) a ha
        have hx' : ZFSet.pair (insert (natOrdZF m) (natOrdZF m)) x ∈ s := by
          rwa [← natOrdZF_succ m]
        obtain ⟨z, hzR, haz, hzx⟩ := hhop (natOrdZF m) hmk a haR x hxR ha hx'
        have hadj₁ : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Adj
            ⟨a, ha'⟩ ⟨z, hzR⟩ :=
          zfSimpleGraph_adj.mpr
            ⟨mt (congrArg Subtype.val) (endpoints_of_mem_shelahSoiferEdgesZF haz).2.2, haz⟩
        have hadj₂ : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Adj
            ⟨z, hzR⟩ ⟨x, hxR⟩ :=
          zfSimpleGraph_adj.mpr
            ⟨mt (congrArg Subtype.val) (endpoints_of_mem_shelahSoiferEdgesZF hzx).2.2, hzx⟩
        refine ⟨hxR, (w₀.concat hadj₁).concat hadj₂, ?_⟩
        rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat]
        obtain ⟨r, hr⟩ := hw₀; exact ⟨r + 1, by omega⟩
    obtain ⟨hv', w, hw⟩ := hind n le_rfl v.1 hk
    exact ⟨w, hw⟩
  · obtain ⟨n, hn⟩ := heven
    have hlen : w.length = 2 * n := by omega
    let g : Fin (n + 1) → ZFSet.{u} := fun i ↦ ZFSet.pair (natOrdZF i.1) (w.getVert (2 * i.1)).1
    let s := ZFSet.range g
    have hsM : s ∈ M := hrud.range_fin_mem fun i ↦
      hrud.pair_mem (hrud.natCast_toZFSet_mem i.1)
        (mem_realsZF_iff.mp (w.getVert (2 * i.1)).2).1
    have hfunc : ZFSet.IsFunc (insert (natOrdZF n) (natOrdZF n)) (realsZF M) s := by
      refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
        refine ZFSet.pair_mem_prod.mpr ⟨?_, (w.getVert (2 * i.1)).2⟩
        rw [← natOrdZF_succ n]; exact mem_natOrdZF_iff.mpr i.2
      · rw [← natOrdZF_succ n] at ha
        obtain ⟨i, hin, rfl⟩ := mem_natOrdZF_iff_exists.mp ha
        refine ⟨(w.getVert (2 * i)).1, ZFSet.mem_range.mpr ⟨⟨i, hin⟩, rfl⟩, fun y hy ↦ ?_⟩
        obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hy
        obtain ⟨hij, hyEq⟩ := ZFSet.pair_injective hj
        have hji : j.1 = i := natOrdZF_injective hij
        exact hyEq.symm.trans (congrArg (fun k ↦ (w.getVert (2 * k)).1) hji)
    refine evenWalk_iff.mpr ⟨natOrdZF n, mem_omega_iff_exists_natOrdZF.mpr ⟨n, rfl⟩, s, hsM,
      hfunc, ZFSet.mem_range.mpr ⟨0, by simp [g, natOrdZF_zero]⟩,
      ZFSet.mem_range.mpr ⟨Fin.last n, by simp [g, Fin.last, ← hlen]⟩,
      fun m hm a _ b _ hma hmb ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_natOrdZF_iff_exists.mp hm
    obtain ⟨j₁, hj₁⟩ := ZFSet.mem_range.mp hma
    obtain ⟨hj₁k, rfl⟩ := ZFSet.pair_injective hj₁
    have hj₁Eq : j₁.1 = i := natOrdZF_injective hj₁k
    obtain ⟨j₂, hj₂⟩ := ZFSet.mem_range.mp hmb
    obtain ⟨hj₂k, rfl⟩ := ZFSet.pair_injective hj₂
    have hj₂Eq : j₂.1 = i + 1 := natOrdZF_injective (hj₂k.trans (natOrdZF_succ i).symm)
    have h1 : 2 * i < w.length := by omega
    have h2 : 2 * i + 1 < w.length := by omega
    refine ⟨(w.getVert (2 * i + 1)).1, (w.getVert (2 * i + 1)).2, ?_, ?_⟩
    · have hadj := w.adj_getVert_succ h1
      rw [hj₁Eq]; exact (zfSimpleGraph_adj.mp hadj).2
    · have hadj := w.adj_getVert_succ h2
      rw [hj₂Eq, show 2 * (i + 1) = 2 * i + 1 + 1 from by omega]
      exact (zfSimpleGraph_adj.mp hadj).2

/-- Bridge between `OddWalk M u.1 v.1` and existence of an odd-length walk in the
relativized Shelah–Soifer `SimpleGraph`. -/
theorem oddWalk_iff_exists_odd_walk (hrud : M.IsRudimentaryClosed) {u v : ↥(realsZF M)} :
    OddWalk M u.1 v.1 ↔
      ∃ w : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Walk u v, Odd w.length := by
  refine ⟨fun hodd ↦ ?_, fun ⟨w, hodd⟩ ↦ ?_⟩
  · obtain ⟨z, hzR, hvz, heven⟩ := oddWalk_iff.mp hodd
    obtain ⟨w, hw⟩ := (evenWalk_iff_exists_even_walk hrud (v := ⟨z, hzR⟩)).mp heven
    have hzv : ({z, v.1} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M := upair_comm_local v.1 z ▸ hvz
    have hadj : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Adj ⟨z, hzR⟩ v :=
      zfSimpleGraph_adj.mpr
        ⟨mt (congrArg Subtype.val) (endpoints_of_mem_shelahSoiferEdgesZF hzv).2.2, hzv⟩
    refine ⟨w.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat]; exact Even.add_one hw
  · obtain ⟨z, hadj, w', hw'⟩ := odd_walk_split w hodd
    exact oddWalk_iff.mpr ⟨z.1, z.2, (zfSimpleGraph_adj.mp hadj).2,
      (evenWalk_iff_exists_even_walk hrud).mpr ⟨w', hw'⟩⟩

/-- Every `EvenWalk M u.1 v.1` induces an even-length walk in `shelahSoiferGraph` between the
corresponding real numbers. -/
theorem exists_even_walk_of_evenWalk (hrud : M.IsRudimentaryClosed) {u v : ↥(realsZF M)}
    (h : EvenWalk M u.1 v.1) :
    ∃ w : shelahSoiferGraph.Walk (realsZFEquiv M u).1 (realsZFEquiv M v).1, Even w.length := by
  obtain ⟨w, hw⟩ := (evenWalk_iff_exists_even_walk hrud).mp h
  let φ : zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M) →g shelahSoiferGraph :=
    ⟨fun x ↦ (realsZFEquiv M x).1, fun hadj ↦ (zfSimpleGraph_shelahSoifer_adj hrud).mp hadj⟩
  exact ⟨w.map φ, by simpa [SimpleGraph.Walk.length_map] using hw⟩

/-! ### 2. Component Parity Invariants and Color-Fiber Maximality -/

private lemma evenPart_self_mem (hrud : M.IsRudimentaryClosed) {u : ZFSet.{u}}
    (hu : u ∈ realsZF M) : u ∈ evenPart M u :=
  mem_evenPart_iff.mpr ⟨hu, (evenWalk_iff_exists_even_walk hrud (u := ⟨u, hu⟩)
    (v := ⟨u, hu⟩)).mpr ⟨SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩⟩

private lemma evenPart_inter_oddPart (hrud : M.IsRudimentaryClosed) {u : ZFSet.{u}} :
    evenPart M u ∩ oddPart M u = ∅ := by
  ext v; simp only [ZFSet.mem_inter, mem_evenPart_iff, mem_oddPart_iff, ZFSet.notMem_empty,
    iff_false]
  rintro ⟨⟨hv, hev⟩, ⟨_, hodd⟩⟩
  obtain ⟨w₁, hw₁⟩ := (evenWalk_iff_exists_even_walk hrud (u := ⟨u, (evenWalk_endpoints hev).1⟩)
    (v := ⟨v, hv⟩)).mp hev
  obtain ⟨w₂, hw₂⟩ := (oddWalk_iff_exists_odd_walk hrud (u := ⟨u, (evenWalk_endpoints hev).1⟩)
    (v := ⟨v, hv⟩)).mp hodd
  let φ : zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M) →g shelahSoiferGraph :=
    ⟨fun x ↦ (realsZFEquiv M x).1, fun hadj ↦ (zfSimpleGraph_shelahSoifer_adj hrud).mp hadj⟩
  let hwalk := (w₁.append w₂.reverse).map φ
  have hoddSelf : Odd hwalk.length := by
    rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse]
    exact hw₁.add_odd hw₂
  exact Nat.not_odd_iff_even.mpr (even_length_walk_self_shelahSoiferGraph hwalk) hoddSelf

private lemma evenPart_ne_oddPart (hrud : M.IsRudimentaryClosed) {u : ZFSet.{u}}
    (hu : u ∈ realsZF M) : evenPart M u ≠ oddPart M u := fun heq ↦ by
  have hmem : u ∈ evenPart M u ∩ oddPart M u :=
    ZFSet.mem_inter.mpr ⟨evenPart_self_mem hrud hu, heq ▸ evenPart_self_mem hrud hu⟩
  rw [evenPart_inter_oddPart hrud] at hmem
  exact ZFSet.notMem_empty u hmem

private lemma pair_evenOddPart_eq_of_mem_union (hrud : M.IsRudimentaryClosed)
    {u v : ZFSet.{u}} (hv : v ∈ evenPart M u ∪ oddPart M u) :
    ({evenPart M v, oddPart M v} : ZFSet.{u}) = {evenPart M u, oddPart M u} := by
  rcases ZFSet.mem_union.mp hv with hv0 | hv1
  · obtain ⟨hvR, huv⟩ := mem_evenPart_iff.mp hv0
    have huR := (evenWalk_endpoints huv).1
    obtain ⟨wuv, hwuv⟩ := (evenWalk_iff_exists_even_walk hrud (u := ⟨u, huR⟩)
      (v := ⟨v, hvR⟩)).mp huv
    have h0 : evenPart M v = evenPart M u := by
      ext t; simp only [mem_evenPart_iff]; refine and_congr_right fun htR ↦ ?_
      rw [evenWalk_iff_exists_even_walk hrud (u := ⟨v, hvR⟩) (v := ⟨t, htR⟩),
        evenWalk_iff_exists_even_walk hrud (u := ⟨u, huR⟩) (v := ⟨t, htR⟩)]
      exact ⟨fun ⟨wvt, hwvt⟩ ↦ ⟨wuv.append wvt, by
          rw [SimpleGraph.Walk.length_append]; exact hwuv.add hwvt⟩,
        fun ⟨wut, hwut⟩ ↦ ⟨wuv.reverse.append wut, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          exact hwuv.add hwut⟩⟩
    have h1 : oddPart M v = oddPart M u := by
      ext t; simp only [mem_oddPart_iff]; refine and_congr_right fun htR ↦ ?_
      rw [oddWalk_iff_exists_odd_walk hrud (u := ⟨v, hvR⟩) (v := ⟨t, htR⟩),
        oddWalk_iff_exists_odd_walk hrud (u := ⟨u, huR⟩) (v := ⟨t, htR⟩)]
      exact ⟨fun ⟨wvt, hwvt⟩ ↦ ⟨wuv.append wvt, by
          rw [SimpleGraph.Walk.length_append]; exact hwuv.add_odd hwvt⟩,
        fun ⟨wut, hwut⟩ ↦ ⟨wuv.reverse.append wut, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          exact hwuv.add_odd hwut⟩⟩
    rw [h0, h1]
  · obtain ⟨hvR, huv⟩ := mem_oddPart_iff.mp hv1
    have huR := (oddWalk_endpoints huv).1
    obtain ⟨wuv, hwuv⟩ := (oddWalk_iff_exists_odd_walk hrud (u := ⟨u, huR⟩)
      (v := ⟨v, hvR⟩)).mp huv
    have h0 : evenPart M v = oddPart M u := by
      ext t; simp only [mem_evenPart_iff, mem_oddPart_iff]
      refine and_congr_right fun htR ↦ ?_
      rw [evenWalk_iff_exists_even_walk hrud (u := ⟨v, hvR⟩) (v := ⟨t, htR⟩),
        oddWalk_iff_exists_odd_walk hrud (u := ⟨u, huR⟩) (v := ⟨t, htR⟩)]
      exact ⟨fun ⟨wvt, hwvt⟩ ↦ ⟨wuv.append wvt, by
          rw [SimpleGraph.Walk.length_append]; exact hwuv.add_even hwvt⟩,
        fun ⟨wut, hwut⟩ ↦ ⟨wuv.reverse.append wut, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          exact hwuv.add_odd hwut⟩⟩
    have h1 : oddPart M v = evenPart M u := by
      ext t; simp only [mem_oddPart_iff, mem_evenPart_iff]
      refine and_congr_right fun htR ↦ ?_
      rw [oddWalk_iff_exists_odd_walk hrud (u := ⟨v, hvR⟩) (v := ⟨t, htR⟩),
        evenWalk_iff_exists_even_walk hrud (u := ⟨u, huR⟩) (v := ⟨t, htR⟩)]
      exact ⟨fun ⟨wvt, hwvt⟩ ↦ ⟨wuv.append wvt, by
          rw [SimpleGraph.Walk.length_append]; exact hwuv.add_odd hwvt⟩,
        fun ⟨wut, hwut⟩ ↦ ⟨wuv.reverse.append wut, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          exact hwuv.add_even hwut⟩⟩
    rw [h0, h1, upair_comm_local]

/-- Every vertex of the relativized Shelah–Soifer graph `(realsZF M, shelahSoiferEdgesZF M)` has
a neighbor in `realsZF M`. -/
theorem shelahSoiferZF_no_isolated_vertices (hM : M.IsZFModel) :
    ∀ v ∈ realsZF M, ∃ w ∈ realsZF M, ({v, w} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M := by
  intro v hv
  let x : ℝ := (realsZFEquiv M ⟨v, hv⟩).1
  have hxM : realToZFSet.{u} x ∈ M := by
    rw [realToZFSet_realsZFEquiv M ⟨v, hv⟩]; exact (mem_realsZF_iff.mp hv).1
  have hwM : realToZFSet.{u} (x + Real.sqrt 2) ∈ M :=
    realToZFSet_add_mem hM hxM (realToZFSet_sqrt_two_mem hM)
  have hwR : realToZFSet.{u} (x + Real.sqrt 2) ∈ realsZF M :=
    realToZFSet_mem_realsZF_iff.mpr hwM
  refine ⟨realToZFSet (x + Real.sqrt 2), hwR, ?_⟩
  change ({(⟨v, hv⟩ : ↥(realsZF M)).1, (⟨_, hwR⟩ : ↥(realsZF M)).1} : ZFSet.{u}) ∈
    shelahSoiferEdgesZF M
  rw [upair_mem_shelahSoiferEdgesZF_iff hM.isRudimentaryClosed]
  have hEq : (realsZFEquiv M ⟨realToZFSet (x + Real.sqrt 2), hwR⟩).1 = x + Real.sqrt 2 :=
    realToZFSet_injective (realToZFSet_realsZFEquiv M ⟨realToZFSet (x + Real.sqrt 2), hwR⟩)
  rw [hEq]
  exact shelahSoiferGraph_adj_add_sqrt_two x

/-- For any ZFC graph `(V, E)` in `M` with no isolated vertices and any `2`-proper vertex coloring
`f ∈ M`, each color fiber `f⁻¹(i)` (`i ∈ 2`) is an inclusion-maximal independent set in `M`. -/
theorem isZFMaximalIndepSet_colorFiber_of_twoColoring (hM : M.IsZFModel) (hVM : V ∈ M)
    (hG : IsZFGraph V E) (hnoiso : ∀ v ∈ V, ∃ w ∈ V, ({v, w} : ZFSet.{u}) ∈ E)
    (hf : IsZFProperVertexColoring M V E (2 : Ordinal.{u}).toZFSet f)
    (hi : i ∈ (2 : Ordinal.{u}).toZFSet) :
    IsZFMaximalIndepSet M V E (V.sep fun v ↦ ZFSet.pair v i ∈ f) := by
  obtain ⟨h2M, hfM, hfunc, hprop⟩ := isZFProperVertexColoring_iff.mp hf
  have hiM : i ∈ M := hM.isTransitiveClass.mem_of_mem h2M hi
  let S := V.sep fun v ↦ ZFSet.pair v i ∈ f
  have hSM : S ∈ M :=
    sep_mem_of_isDef hM hVM (ZFClass.isDef_pairMem_fixedRight hM ⟨f, hfM⟩ ⟨i, hiM⟩)
  have hSV : S ⊆ V := ZFSet.sep_subset
  have hSind : (zfSimpleGraph V E).IsIndepSet (toVertexSubset V S) := by
    intro x hx y hy _ hadj
    exact hprop x.1 x.2 y.1 y.2 (zfSimpleGraph_adj.mp hadj).2 i
      (ZFSet.mem_sep.mp (mem_toVertexSubset.mp hx)).2
      (ZFSet.mem_sep.mp (mem_toVertexSubset.mp hy)).2
  refine isZFMaximalIndepSet_iff.mpr ⟨isZFIndepSet_iff.mpr ⟨hSM, hSV, hSind⟩,
    fun D' hD' hsub ↦ ZFSet.ext fun v ↦ ⟨fun hv ↦ hsub hv, fun hvD' ↦ ?_⟩⟩
  obtain ⟨_, hD'V, hD'ind⟩ := isZFIndepSet_iff.mp hD'
  have hvV : v ∈ V := hD'V hvD'
  by_contra hvS
  obtain ⟨j, hjf, _⟩ := hfunc.2 v hvV
  have hj2 : j ∈ (2 : Ordinal.{u}).toZFSet := (ZFSet.pair_mem_prod.mp (hfunc.1 hjf)).2
  have hji : j ≠ i := fun h ↦ hvS (ZFSet.mem_sep.mpr ⟨hvV, h ▸ hjf⟩)
  obtain ⟨w, hwV, hvwE⟩ := hnoiso v hvV
  have hne : v ≠ w := by
    intro h; subst h
    obtain ⟨a, _, b, _, hne, heq⟩ := isZFGraph_iff.mp hG _ hvwE
    rcases upair_eq_iff_local.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
  obtain ⟨k, hkf, _⟩ := hfunc.2 w hwV
  have hk2 : k ∈ (2 : Ordinal.{u}).toZFSet := (ZFSet.pair_mem_prod.mp (hfunc.1 hkf)).2
  have hjk : j ≠ k := fun h ↦ hprop v hvV w hwV hvwE j hjf (h ▸ hkf)
  have hki : k = i := by
    rcases mem_two_toZFSet_iff.mp hi with rfl | rfl <;>
      rcases mem_two_toZFSet_iff.mp hj2 with rfl | rfl <;>
      rcases mem_two_toZFSet_iff.mp hk2 with rfl | rfl <;>
      first | rfl | exact absurd rfl hji | exact absurd rfl hjk
  have hwD' : w ∈ D' := hsub (ZFSet.mem_sep.mpr ⟨hwV, hki ▸ hkf⟩)
  have hvwAdj : (zfSimpleGraph V E).Adj ⟨v, hvV⟩ ⟨w, hwV⟩ :=
    zfSimpleGraph_adj.mpr ⟨mt (congrArg Subtype.val) hne, hvwE⟩
  exact hD'ind (mem_toVertexSubset.mpr hvD') (mem_toVertexSubset.mpr hwD')
    (mt (congrArg Subtype.val) hne) hvwAdj

/-- Each color fiber of any `2`-proper vertex coloring of `(realsZF M, shelahSoiferEdgesZF M)` is
an inclusion-maximal independent set inside `M`. -/
theorem shelahSoiferZF_colorFiber_isZFMaximalIndepSet (hM : M.IsZFModel) {f i : ZFSet.{u}}
    (hf : IsZFProperVertexColoring M (realsZF M) (shelahSoiferEdgesZF M)
      (2 : Ordinal.{u}).toZFSet f)
    (hi : i ∈ (2 : Ordinal.{u}).toZFSet) :
    IsZFMaximalIndepSet M (realsZF M) (shelahSoiferEdgesZF M)
      ((realsZF M).sep fun v ↦ ZFSet.pair v i ∈ f) :=
  isZFMaximalIndepSet_colorFiber_of_twoColoring hM (realsZF_mem hM) (isZFGraph_shelahSoifer M)
    (shelahSoiferZF_no_isolated_vertices hM) hf hi

/-! ### 3. Main $\mathsf{ZF}$ Properties of the Relativized Shelah–Soifer Graph -/

/-- Under $\mathsf{AC}_2$ inside a transitive $\mathsf{ZF}$ model `M`, the relativized
Shelah–Soifer graph `(realsZF M, shelahSoiferEdgesZF M)` admits a $2$-proper vertex coloring. -/
theorem shelahSoiferZF_two_colorable_of_ac2 (hM : M.IsZFModel) (hac2 : SatisfiesAC2 M) :
    IsZFProperVertexColorable M (realsZF M) (shelahSoiferEdgesZF M)
      (2 : Ordinal.{u}).toZFSet := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have hQ : (realsZF M).powerset.sep (· ∈ M) ∈ M := hM.satisfiesPowerset.powerset_sep_mem hrM
  have hR : ((realsZF M).powerset.sep (· ∈ M)).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset.powerset_sep_mem hQ
  let P := (((realsZF M).powerset.sep (· ∈ M)).powerset.sep (· ∈ M)).sep fun p ↦
    ∃ u ∈ realsZF M, p = ({evenPart M u, oddPart M u} : ZFSet.{u})
  have hPM : P ∈ M := sep_mem_of_isDef hM hR <| (isDefTerm_const hrM).bex htr <|
    (isDefTerm_var 1).eq (((isDefTerm_evenPart hM).atVar 0).upair hM
      ((isDefTerm_oddPart hM).atVar 0))
  have hP2 : ∀ a ∈ P, ∃ A B : ZFSet.{u}, A ≠ B ∧ a = {A, B} := by
    intro a ha
    obtain ⟨_, u, huR, rfl⟩ := ZFSet.mem_sep.mp ha
    exact ⟨evenPart M u, oddPart M u, evenPart_ne_oddPart hrud huR, rfl⟩
  obtain ⟨c, hcM, hcfunc, hcmem⟩ := hasChoiceFunc_iff.mp (satisfiesAC2_iff.mp hac2 P hPM hP2)
  let D := (realsZF M).sep fun v ↦
    ∃ C_sel ∈ M, ZFSet.pair ({evenPart M v, oddPart M v} : ZFSet.{u}) C_sel ∈ c ∧ v ∈ C_sel
  have hDM : D ∈ M := sep_mem_of_isDef hM hrM <|
    (ZFClass.IsDef.ex (((((isDefTerm_evenPart hM).atVar 1).upair hM
      ((isDefTerm_oddPart hM).atVar 1)).pair hM (isDefTerm_var 0)).mem
        (isDefTerm_const hcM) |>.and ((isDefTerm_var 1).mem (isDefTerm_var 0)))).congr fun _ ↦
      ⟨fun ⟨C_sel, hCM, hC⟩ ↦ ⟨⟨C_sel, hCM⟩, hC⟩, fun ⟨C_sel, hC⟩ ↦ ⟨C_sel.1, C_sel.2, hC⟩⟩
  have hpair_in_P : ∀ {u}, u ∈ realsZF M → ({evenPart M u, oddPart M u} : ZFSet.{u}) ∈ P := by
    intro u huR
    have huM := (mem_realsZF_iff.mp huR).1
    have h0M : evenPart M u ∈ M := evenPart_mem hM huM
    have h1M : oddPart M u ∈ M := oddPart_mem hM huM
    have h0Q : evenPart M u ∈ (realsZF M).powerset.sep (· ∈ M) :=
      ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ h ↦ (ZFSet.mem_sep.mp h).1, h0M⟩
    have h1Q : oddPart M u ∈ (realsZF M).powerset.sep (· ∈ M) :=
      ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ h ↦ (ZFSet.mem_sep.mp h).1, h1M⟩
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ h ↦ ?_,
      hrud.upair_mem h0M h1M⟩, u, huR, rfl⟩
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at h
    exact h.elim (· ▸ h0Q) (· ▸ h1Q)
  have hedge_xor : ∀ {u v : ZFSet.{u}}, ({u, v} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M →
      (u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D) := by
    intro u v huvE
    obtain ⟨huR, hvR, _⟩ := endpoints_of_mem_shelahSoiferEdgesZF huvE
    have hv1 : v ∈ oddPart M u := mem_oddPart_iff.mpr ⟨hvR, oddWalk_iff.mpr
      ⟨u, huR, upair_comm_local u v ▸ huvE,
        (evenWalk_iff_exists_even_walk hrud (u := ⟨u, huR⟩) (v := ⟨u, huR⟩)).mpr
          ⟨SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩⟩⟩
    have huvPairEq : ({evenPart M v, oddPart M v} : ZFSet.{u}) = {evenPart M u, oddPart M u} :=
      pair_evenOddPart_eq_of_mem_union hrud (ZFSet.mem_union.mpr (Or.inr hv1))
    obtain ⟨C_sel, hC_pair, hC_uniq⟩ := hcfunc.2 _ (hpair_in_P huR)
    have hC_mem : C_sel ∈ ({evenPart M u, oddPart M u} : ZFSet.{u}) :=
      hcmem _ (hpair_in_P huR) _ hC_pair
    have hCM : C_sel ∈ M :=
      ZFClass.pair_right_mem_of_isTransitive htr (htr.mem_of_mem hcM hC_pair)
    have hu_in_D_iff : u ∈ D ↔ u ∈ C_sel := by
      refine ⟨fun huD ↦ ?_, fun huC ↦ ZFSet.mem_sep.mpr ⟨huR, C_sel, hCM, hC_pair, huC⟩⟩
      obtain ⟨_, C', _, hC', huC'⟩ := ZFSet.mem_sep.mp huD
      exact hC_uniq C' hC' ▸ huC'
    have hv_in_D_iff : v ∈ D ↔ v ∈ C_sel := by
      refine ⟨fun hvD ↦ ?_, fun hvC ↦ ZFSet.mem_sep.mpr
        ⟨hvR, C_sel, hCM, huvPairEq.symm ▸ hC_pair, hvC⟩⟩
      obtain ⟨_, C', _, hC', hvC'⟩ := ZFSet.mem_sep.mp hvD
      exact hC_uniq C' (huvPairEq ▸ hC') ▸ hvC'
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hC_mem
    rcases hC_mem with rfl | rfl
    · refine Or.inl ⟨hu_in_D_iff.mpr (evenPart_self_mem hrud huR), fun hvD ↦ ?_⟩
      have hmem : v ∈ evenPart M u ∩ oddPart M u :=
        ZFSet.mem_inter.mpr ⟨hv_in_D_iff.mp hvD, hv1⟩
      rw [evenPart_inter_oddPart hrud] at hmem; exact ZFSet.notMem_empty v hmem
    · refine Or.inr ⟨fun huD ↦ ?_, hv_in_D_iff.mpr hv1⟩
      have hmem : u ∈ evenPart M u ∩ oddPart M u :=
        ZFSet.mem_inter.mpr ⟨evenPart_self_mem hrud huR, hu_in_D_iff.mp huD⟩
      rw [evenPart_inter_oddPart hrud] at hmem; exact ZFSet.notMem_empty u hmem
  have h2M : (2 : Ordinal.{u}).toZFSet ∈ M := hrud.natCast_toZFSet_mem 2
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  let f := ((realsZF M).prod (2 : Ordinal.{u}).toZFSet).sep fun p ↦
    ∃ v ∈ realsZF M, (v ∈ D ∧ p = ZFSet.pair v ∅) ∨ (v ∉ D ∧ p = ZFSet.pair v {∅})
  have hfM : f ∈ M := sep_mem_of_isDef hM (hrud.prod_mem hrM h2M) <|
    (isDefTerm_const hrM).bex htr <|
      (((isDefTerm_var 0).mem (isDefTerm_const hDM)).and
        ((isDefTerm_var 1).eq ((isDefTerm_var 0).pair hM (isDefTerm_const h0M)))).or
      ((((isDefTerm_var 0).mem (isDefTerm_const hDM)).not).and
        ((isDefTerm_var 1).eq ((isDefTerm_var 0).pair hM (isDefTerm_const h1M))))
  have hffunc : ZFSet.IsFunc (realsZF M) (2 : Ordinal.{u}).toZFSet f := by
    refine ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun v hvR ↦ ?_⟩
    by_cases hvD : v ∈ D
    · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hvR, empty_mem_two_toZFSet⟩,
        v, hvR, Or.inl ⟨hvD, rfl⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, v', _, ⟨_, hp⟩ | ⟨hv'D, hp⟩⟩ := ZFSet.mem_sep.mp hy
      · exact (ZFSet.pair_injective hp).2
      · exact absurd ((ZFSet.pair_injective hp).1 ▸ hvD) hv'D
    · refine ⟨{∅}, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hvR, singleton_empty_mem_two_toZFSet⟩,
          v, hvR, Or.inr ⟨hvD, rfl⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, v', _, ⟨hv'D, hp⟩ | ⟨_, hp⟩⟩ := ZFSet.mem_sep.mp hy
      · exact absurd ((ZFSet.pair_injective hp).1 ▸ hv'D) hvD
      · exact (ZFSet.pair_injective hp).2
  refine isZFProperVertexColorable_iff.mpr ⟨f, isZFProperVertexColoring_iff.mpr
    ⟨h2M, hfM, hffunc, fun u huR v hvR huvE col huc hvc ↦ ?_⟩⟩
  obtain ⟨_, u', _, ⟨hu'D, hpu⟩ | ⟨hu'D, hpu⟩⟩ := ZFSet.mem_sep.mp huc <;>
    obtain ⟨_, v', _, ⟨hv'D, hpv⟩ | ⟨hv'D, hpv⟩⟩ := ZFSet.mem_sep.mp hvc <;>
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpu <;>
    obtain ⟨rfl, hcol⟩ := ZFSet.pair_injective hpv
  · rcases hedge_xor huvE with ⟨_, hvD⟩ | ⟨huD, _⟩
    · exact hvD hv'D
    · exact huD hu'D
  · exact empty_ne_singleton_empty hcol
  · exact empty_ne_singleton_empty hcol.symm
  · rcases hedge_xor huvE with ⟨huD, _⟩ | ⟨_, hvD⟩
    · exact hu'D huD
    · exact hv'D hvD

/-- Under $\mathsf{AC}_2$ inside a transitive $\mathsf{ZF}$ model `M`, the relativized
Shelah–Soifer graph `(realsZF M, shelahSoiferEdgesZF M)` admits a minimal dominating set in
`M`. -/
theorem shelahSoiferZF_hasMinimalDominatingSet (hM : M.IsZFModel) (hac2 : SatisfiesAC2 M) :
    HasMinimalDominatingSet M (realsZF M) (shelahSoiferEdgesZF M) := by
  obtain ⟨f, hf⟩ := isZFProperVertexColorable_iff.mp (shelahSoiferZF_two_colorable_of_ac2 hM hac2)
  exact hasMinimalDominatingSet_iff.mpr
    ⟨_, (shelahSoiferZF_colorFiber_isZFMaximalIndepSet hM hf
      empty_mem_two_toZFSet).isZFMinimalDominatingSet hM (realsZF_mem hM)⟩

private lemma shelahSoiferGraph_isIndepSet_of_isZFIndepSet (hrud : M.IsRudimentaryClosed)
    {S : ZFSet.{u}} (hS : IsZFIndepSet M (realsZF M) (shelahSoiferEdgesZF M) S) :
    shelahSoiferGraph.IsIndepSet {x : ℝ | realToZFSet.{u} x ∈ S} := by
  obtain ⟨_, hSsub, hSind⟩ := isZFIndepSet_iff.mp hS
  intro x hx y hy hne hadj
  have hxR : realToZFSet.{u} x ∈ realsZF M := hSsub hx
  have hyR : realToZFSet.{u} y ∈ realsZF M := hSsub hy
  have hxy : (⟨realToZFSet x, hxR⟩ : ↥(realsZF M)) ≠ ⟨realToZFSet y, hyR⟩ :=
    fun h ↦ hne (realToZFSet_injective (congrArg Subtype.val h))
  have hadjZF : (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Adj
      ⟨realToZFSet x, hxR⟩ ⟨realToZFSet y, hyR⟩ := by
    rw [zfSimpleGraph_shelahSoifer_adj hrud]
    have hxEq : (realsZFEquiv M ⟨realToZFSet x, hxR⟩).1 = x :=
      realToZFSet_injective (realToZFSet_realsZFEquiv M ⟨realToZFSet x, hxR⟩)
    have hyEq : (realsZFEquiv M ⟨realToZFSet y, hyR⟩).1 = y :=
      realToZFSet_injective (realToZFSet_realsZFEquiv M ⟨realToZFSet y, hyR⟩)
    rwa [hxEq, hyEq]
  exact hSind (mem_toVertexSubset.mpr hx) (mem_toVertexSubset.mpr hy) hxy hadjZF

/-- **Proposition 3.2(2) (internalized in `M`)**: every independent set `S` of the relativized
Shelah–Soifer graph `(realsZF M, shelahSoiferEdgesZF M)` is either not Carathéodory
Lebesgue measurable in `M` (`IsZFLebesgueMeasurable M S`) or has internal $\sigma$-finite
Lebesgue measure zero in `M` (`zfLebesgueMeasure M S = 0`). -/
theorem shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero
    (hM : M.IsZFModel) {S : ZFSet.{u}}
    (hS : IsZFIndepSet M (realsZF M) (shelahSoiferEdgesZF M) S) :
    ¬ IsZFLebesgueMeasurable M S ∨ zfLebesgueMeasure M S = 0 := by
  by_cases hm : IsZFLebesgueMeasurable M S
  · refine Or.inr (eq_zero_or_pos (zfLebesgueMeasure M S) |>.resolve_right fun hpos ↦ ?_)
    obtain ⟨u, huS, v, hvS, q, hdiff⟩ :=
      exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos hM hm hpos
    obtain ⟨_, hSsub, hSind⟩ := isZFIndepSet_iff.mp hS
    have huR := hSsub huS; have hvR := hSsub hvS
    have hadjS : shelahSoiferGraph.Adj (realsZFEquiv M ⟨v, hvR⟩).1
        (realsZFEquiv M ⟨u, huR⟩).1 := by
      rw [← zfToReal_eq_realsZFEquiv hvR, ← zfToReal_eq_realsZFEquiv huR,
        shelahSoiferGraph_adj, isShelahSoiferDiff_iff]
      exact Or.inl ⟨q, hdiff⟩
    have hadjZF := (zfSimpleGraph_shelahSoifer_adj hM.isRudimentaryClosed).mpr hadjS
    exact hSind (mem_toVertexSubset.mpr hvS) (mem_toVertexSubset.mpr huS) hadjZF.ne hadjZF
  · exact Or.inl hm

/-- Finite-outer-measure form of internalized Proposition 3.2(2) in `M`: if an independent set `S`
of `(realsZF M, shelahSoiferEdgesZF M)` has finite internal outer measure
`zfLebesgueOuterMeasure M S < ⊤`, then `S` is either not Carathéodory measurable in `M` or has
internal outer measure zero. -/
theorem shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_outerMeasure_zero_of_lt_top
    (hM : M.IsZFModel) {S : ZFSet.{u}}
    (hS : IsZFIndepSet M (realsZF M) (shelahSoiferEdgesZF M) S)
    (hlt : zfLebesgueOuterMeasure M S < ⊤) :
    ¬ IsZFLebesgueMeasurable M S ∨ zfLebesgueOuterMeasure M S = 0 := by
  by_cases hm : IsZFLebesgueMeasurable M S
  · refine Or.inr (eq_zero_or_pos (zfLebesgueOuterMeasure M S) |>.resolve_right fun hpos ↦ ?_)
    obtain ⟨u, huS, v, hvS, q, hdiff⟩ :=
      exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueOuterMeasure_pos_of_lt_top hM hm hpos hlt
    obtain ⟨_, hSsub, hSind⟩ := isZFIndepSet_iff.mp hS
    have huR := hSsub huS; have hvR := hSsub hvS
    have hadjS : shelahSoiferGraph.Adj (realsZFEquiv M ⟨v, hvR⟩).1
        (realsZFEquiv M ⟨u, huR⟩).1 := by
      rw [← zfToReal_eq_realsZFEquiv hvR, ← zfToReal_eq_realsZFEquiv huR,
        shelahSoiferGraph_adj, isShelahSoiferDiff_iff]
      exact Or.inl ⟨q, hdiff⟩
    have hadjZF := (zfSimpleGraph_shelahSoifer_adj hM.isRudimentaryClosed).mpr hadjS
    exact hSind (mem_toVertexSubset.mpr hvS) (mem_toVertexSubset.mpr huS) hadjZF.ne hadjZF
  · exact Or.inl hm

/-- Ambient-trace form of Proposition 3.2(2): every independent set `S` of the relativized
Shelah–Soifer graph cuts out a subset `{x : ℝ | realToZFSet x ∈ S}` of ambient `ℝ` that is either
not Lebesgue null-measurable or of ambient `MeasureTheory.volume` zero. (Coincides with
`shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero` when `M = Set.univ`.) -/
theorem shelahSoiferZF_indepSet_not_nullMeasurable_or_volume_zero
    (hrud : M.IsRudimentaryClosed) {S : ZFSet.{u}}
    (hS : IsZFIndepSet M (realsZF M) (shelahSoiferEdgesZF M) S) :
    ¬ MeasureTheory.NullMeasurableSet {x : ℝ | realToZFSet.{u} x ∈ S} MeasureTheory.volume ∨
      MeasureTheory.volume {x : ℝ | realToZFSet.{u} x ∈ S} = 0 :=
  shelahSoiferGraph_indepSet_not_nullMeasurable_or_volume_zero
    (shelahSoiferGraph_isIndepSet_of_isZFIndepSet hrud hS)

/-- Ambient Borel-trace form of Proposition 3.2(2): every independent set `S` of the relativized
Shelah–Soifer graph cuts out a subset `{x : ℝ | realToZFSet x ∈ S}` of ambient `ℝ` that is either
not Borel-measurable or of ambient `MeasureTheory.volume` zero. -/
theorem shelahSoiferZF_indepSet_not_measurableSet_or_volume_zero
    (hrud : M.IsRudimentaryClosed) {S : ZFSet.{u}}
    (hS : IsZFIndepSet M (realsZF M) (shelahSoiferEdgesZF M) S) :
    ¬ MeasurableSet {x : ℝ | realToZFSet.{u} x ∈ S} ∨
      MeasureTheory.volume {x : ℝ | realToZFSet.{u} x ∈ S} = 0 :=
  shelahSoiferGraph_indepSet_not_measurableSet_or_volume_zero
    (shelahSoiferGraph_isIndepSet_of_isZFIndepSet hrud hS)

attribute [nolint defsWithUnderscore] EvenWalk OddWalk

end Papers.arxiv_2309_06116
