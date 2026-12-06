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
public import Papers.arxiv_2309_06116.WellOrderedGraphs
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Section 5 Graph Constructions: $G_2$, $G_2^1$, $G_3$, and $G_4$

Constructions and basic properties (membership in an arbitrary transitive $\mathsf{ZF}$ model
`M`, graph well-formedness, infinitude, local finiteness, connectedness, and local neighbor
structure) for the four graphs $G_2$, $G_2^1$, $G_3$, and $G_4$ used in Section 5 of Amitayu
Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and
covering properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved under standard Lean
axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U fam famB e i j x y z : ZFSet.{u}}

/-! ### 1. Internal Definability Combinators and Choice-Free `ZFSet` Helpers -/

private lemma vecCons_succ_ig {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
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
    simp only [Matrix.cons_val_zero, vecCons_succ_ig]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsDT.mem {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ_ig]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsDT.pair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ig]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.upair (hM : M.IsZFModel) {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ_ig]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.succ (hM : M.IsZFModel) {k : ℕ} {t : (Fin k → M) → ZFSet.{u}}
    (ht : IsDT M k t) : IsDT M k (fun xs ↦ insert (t xs) (t xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.succ_mem (ht.1 xs),
    (ZFClass.IsDef.ex (ht.lift.2.and
      ((ZFClass.zfDef_isInsert.toIsDef hM).relabel ![0, 0, 1]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ_ig]
      exact ⟨fun h ↦ ⟨⟨_, ht.1 (xs ∘ Fin.succ)⟩, rfl, h⟩, fun ⟨_, h1, hi⟩ ↦ h1 ▸ hi⟩⟩

private lemma IsDT.bex (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((dtVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ_ig]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma sep_mem_isDef_ig (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

private noncomputable def natZF_ig (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private lemma natZF_ig_injective : Function.Injective natZF_ig.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma natZF_ig_mem_omega (n : ℕ) : natZF_ig.{u} n ∈ ZFSet.omega.{u} := by
  rw [ZFSet.omega_eq_toZFSet_omega0, natZF_ig, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private lemma mem_omega_iff_natZF_ig {z : ZFSet.{u}} :
    z ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, z = natZF_ig n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨_, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

private lemma insert_natZF_ig (n : ℕ) :
    insert (natZF_ig.{u} n) (natZF_ig n) = natZF_ig (n + 1) := by
  simp [natZF_ig, Nat.cast_add, Nat.cast_one]

private lemma empty_eq_natZF_ig_zero : (∅ : ZFSet.{u}) = natZF_ig.{u} 0 := by
  simp [natZF_ig]

private lemma upair_comm_ig (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) = {b, a} := by
  ext z; simp [or_comm]

private lemma upair_eq_iff_ig {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ upair_comm_ig _ _)⟩
  have ha : a = c ∨ a = d := by simpa using ZFSet.ext_iff.mp h a
  have hb : b = c ∨ b = d := by simpa using ZFSet.ext_iff.mp h b
  have hc : c = a ∨ c = b := by simpa using (ZFSet.ext_iff.mp h c).symm
  have hd : d = a ∨ d = b := by simpa using (ZFSet.ext_iff.mp h d).symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases hd with rfl | rfl <;> simp
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hc with rfl | rfl <;> simp

private lemma ne_insert_self_zf (z : ZFSet.{u}) : z ≠ insert z z := fun h ↦
  lt_irrefl z.rank (ZFSet.rank_lt_of_mem ((congrArg (z ∈ ·) h).mpr (ZFSet.mem_insert z z)))

private lemma unique_index_of_disjoint {fam : ZFSet.{u}}
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    {i j A B x : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hj : j ∈ ZFSet.omega)
    (hiA : ZFSet.pair i A ∈ fam) (hjB : ZFSet.pair j B ∈ fam) (hxA : x ∈ A) (hxB : x ∈ B) :
    i = j := by
  by_contra hne
  exact ZFSet.notMem_empty x (hdisj i hi j hj hne A B hiA hjB ▸ ZFSet.mem_inter.mpr ⟨hxA, hxB⟩)

private lemma finite_subset_of_inj_set {S U : ZFSet.{u}} (hU : Finite ↥U) (hSU : S ⊆ U) :
    Finite ↥S :=
  @Finite.of_injective ↥S ↥U hU (fun x ↦ ⟨x.1, hSU x.2⟩) fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ↥U → _) h)

private lemma finite_union_set {A B : ZFSet.{u}} (hA : Finite ↥A) (hB : Finite ↥B) :
    Finite ↥(A ∪ B) := by
  have := hA; have := hB
  exact Finite.of_surjective
    (Sum.elim (fun a : ↥A ↦ (⟨a.1, ZFSet.mem_union.mpr (.inl a.2)⟩ : ↥(A ∪ B)))
      (fun b : ↥B ↦ ⟨b.1, ZFSet.mem_union.mpr (.inr b.2)⟩))
    fun ⟨z, hz⟩ ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ ⟨.inl ⟨z, h⟩, rfl⟩)
      (fun h ↦ ⟨.inr ⟨z, h⟩, rfl⟩)

private lemma finite_insert_set (c : ZFSet.{u}) {A : ZFSet.{u}} (hA : Finite ↥A) :
    Finite ↥(insert c A) := by
  have := hA
  exact Finite.of_surjective
    (Sum.elim (fun _ : Unit ↦ (⟨c, ZFSet.mem_insert _ _⟩ : ↥(insert c A)))
      (fun a : ↥A ↦ ⟨a.1, ZFSet.mem_insert_of_mem _ a.2⟩))
    fun ⟨z, hz⟩ ↦ (ZFSet.mem_insert_iff.mp hz).elim (fun h ↦ ⟨.inl (), Subtype.ext h.symm⟩)
      (fun h ↦ ⟨.inr ⟨z, h⟩, rfl⟩)

private lemma finite_singleton_set (c : ZFSet.{u}) : Finite ↥({c} : ZFSet.{u}) :=
  Finite.of_surjective
    (fun _ : Unit ↦ (⟨c, ZFSet.mem_singleton.mpr rfl⟩ : ↥({c} : ZFSet.{u})))
    fun ⟨_, hz⟩ ↦ ⟨(), Subtype.ext (ZFSet.mem_singleton.mp hz).symm⟩

private lemma finite_neighborSet_of_bound {V E U : ZFSet.{u}} {v : ↥V} (hU : Finite ↥U)
    (hsub : ∀ w : ↥V, (zfSimpleGraph V E).Adj v w → w.1 ∈ U) :
    ((zfSimpleGraph V E).neighborSet v).Finite := by
  have _ : Finite ((zfSimpleGraph V E).neighborSet v) :=
    @Finite.of_injective ((zfSimpleGraph V E).neighborSet v) ↥U hU
      (fun w ↦ ⟨w.1.1, hsub w.1 w.2⟩) fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥U → _) h))
  exact Set.toFinite _

/-! ### 2. The Graph $G_2$ -/

/-- Canonical root vertex $t$ of $G_2$, disjoint from `(zfRange fam).sUnion`. -/
noncomputable def g2Root (fam : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (zfRange fam).sUnion ∅
theorem g2Root_def (fam : ZFSet.{u}) : g2Root fam = ZFSet.pair (zfRange fam).sUnion ∅ := by rfl

theorem g2Root_notMem_sUnion (fam : ZFSet.{u}) : g2Root fam ∉ (zfRange fam).sUnion :=
  pair_notMem_left (zfRange fam).sUnion ∅

/-- Vertex set of $G_2$ (`{g2Root fam} ∪ (zfRange fam).sUnion`). -/
noncomputable def g2Verts (fam : ZFSet.{u}) : ZFSet.{u} :=
  insert (g2Root fam) (zfRange fam).sUnion
theorem g2Verts_def (fam : ZFSet.{u}) :
    g2Verts fam = insert (g2Root fam) (zfRange fam).sUnion := by rfl
@[simp, grind =] theorem mem_g2Verts :
    z ∈ g2Verts fam ↔ z = g2Root fam ∨ z ∈ (zfRange fam).sUnion := by
  simp [g2Verts_def, ZFSet.mem_insert_iff]

/-- Edge set of $G_2$ in `M` over a family `fam` indexed by `ZFSet.omega`. -/
noncomputable def g2Edges (M : ZFClass.{u}) (fam : ZFSet.{u}) : ZFSet.{u} :=
  ((g2Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y}) ∨
    (∃ A ∈ zfRange fam, ZFSet.pair ∅ A ∈ fam ∧ ∃ x ∈ A, e = {g2Root fam, x})
theorem g2Edges_def (M : ZFClass.{u}) (fam : ZFSet.{u}) : g2Edges M fam =
    ((g2Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y}) ∨
      (∃ A ∈ zfRange fam, ZFSet.pair ∅ A ∈ fam ∧ ∃ x ∈ A, e = {g2Root fam, x}) := by rfl

@[simp, grind =] theorem mem_g2Edges : e ∈ g2Edges M fam ↔
    e ∈ (g2Verts fam).powerset.sep (· ∈ M) ∧
    ((∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y}) ∨
    (∃ A ∈ zfRange fam, ZFSet.pair ∅ A ∈ fam ∧ ∃ x ∈ A, e = {g2Root fam, x})) := by
  rw [g2Edges_def, ZFSet.mem_sep]

private lemma g2_upair_mem_powerset (hM : M.IsZFModel) (hVM : g2Verts fam ∈ M)
    {u v : ZFSet.{u}} (hu : u ∈ g2Verts fam) (hv : v ∈ g2Verts fam) :
    ({u, v} : ZFSet.{u}) ∈ (g2Verts fam).powerset.sep (· ∈ M) :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hVM hu)
      (hM.isTransitiveClass.mem_of_mem hVM hv)⟩

theorem g2Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g2Verts fam ∈ M :=
  let hrud := hM.isRudimentaryClosed
  let hUM := hrud.sUnion_mem (zfRange_mem hM hfamM)
  hrud.insert_mem (hrud.pair_mem hUM hrud.empty_mem) hUM

theorem g2Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g2Edges M fam ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have htM : g2Root fam ∈ M := hrud.pair_mem (hrud.sUnion_mem hrfM) hrud.empty_mem
  have hPM : (g2Verts fam).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (g2Verts_mem hM hfamM)
  rw [g2Edges_def]
  exact sep_mem_isDef_ig hM hPM <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 1).bex htr <|
        ((dtVar 1).eq (dtVar 0)).not.and ((dtVar 4).eq ((dtVar 1).upair hM (dtVar 0)))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 2).pair hM (dtVar 1)).mem (dtConst hfamM)).and <|
      ((((dtVar 2).succ hM).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 1).bex htr <| (dtVar 1).bex htr <|
        (dtVar 5).eq ((dtVar 1).upair hM (dtVar 0))).or <|
    ((dtConst hrfM).bex htr <|
      (((dtConst hrud.empty_mem).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 2).eq ((dtConst htM).upair hM (dtVar 0)))

theorem g2_mem_edges_within (hM : M.IsZFModel) (hfamM : fam ∈ M)
    {n A x y : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hnA : ZFSet.pair n A ∈ fam)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : ({x, y} : ZFSet.{u}) ∈ g2Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
  have hxV : x ∈ g2Verts fam := mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  have hyV : y ∈ g2Verts fam := mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩))
  exact mem_g2Edges.mpr ⟨g2_upair_mem_powerset hM (g2Verts_mem hM hfamM) hxV hyV,
    Or.inl ⟨n, hn, A, hAR, hnA, x, hx, y, hy, hne, rfl⟩⟩

theorem g2_mem_edges_step (hM : M.IsZFModel) (hfamM : fam ∈ M)
    {n A B x y : ZFSet.{u}} (hn : n ∈ ZFSet.omega)
    (hnA : ZFSet.pair n A ∈ fam) (hnB : ZFSet.pair (insert n n) B ∈ fam)
    (hx : x ∈ A) (hy : y ∈ B) : ({x, y} : ZFSet.{u}) ∈ g2Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
  have hBR : B ∈ zfRange fam := mem_zfRange.mpr ⟨insert n n, hnB⟩
  have hxV : x ∈ g2Verts fam := mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  have hyV : y ∈ g2Verts fam := mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩))
  exact mem_g2Edges.mpr ⟨g2_upair_mem_powerset hM (g2Verts_mem hM hfamM) hxV hyV,
    Or.inr (.inl ⟨n, hn, A, hAR, B, hBR, hnA, hnB, x, hx, y, hy, rfl⟩)⟩

theorem g2_mem_edges_root (hM : M.IsZFModel) (hfamM : fam ∈ M)
    {A x : ZFSet.{u}} (h0A : ZFSet.pair ∅ A ∈ fam) (hx : x ∈ A) :
    ({g2Root fam, x} : ZFSet.{u}) ∈ g2Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨∅, h0A⟩
  have htV : g2Root fam ∈ g2Verts fam := mem_g2Verts.mpr (.inl rfl)
  have hxV : x ∈ g2Verts fam := mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  exact mem_g2Edges.mpr ⟨g2_upair_mem_powerset hM (g2Verts_mem hM hfamM) htV hxV,
    Or.inr (.inr ⟨A, hAR, h0A, x, hx, rfl⟩)⟩

theorem g2_adj_cases
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    {u v A B : ZFSet.{u}} {k m : ℕ}
    (huv : ({u, v} : ZFSet.{u}) ∈ g2Edges M fam)
    (hkA : ZFSet.pair (k : Ordinal.{u}).toZFSet A ∈ fam)
    (hmB : ZFSet.pair (m : Ordinal.{u}).toZFSet B ∈ fam)
    (hu : u ∈ A) (hv : v ∈ B) :
    k = m ∨ m = k + 1 ∨ k = m + 1 := by
  have hkω : natZF_ig.{u} k ∈ ZFSet.omega := natZF_ig_mem_omega k
  have hmω : natZF_ig.{u} m ∈ ZFSet.omega := natZF_ig_mem_omega m
  rcases (mem_g2Edges.mp huv).2 with
      ⟨n, hn, A', _, hnA', x, hx, y, hy, _, hp⟩ |
      ⟨n, hn, A', _, B', _, hnA', hnB', x, hx, y, hy, hp⟩ |
      ⟨A', _, _, x, _, hp⟩
  · rcases upair_eq_iff_ig.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hx
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hy
      exact Or.inl (natZF_ig_injective (h1.trans h2.symm))
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hy
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hx
      exact Or.inl (natZF_ig_injective (h1.trans h2.symm))
  · obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
    have hr1 : insert (natZF_ig.{u} r) (natZF_ig r) = natZF_ig (r + 1) := insert_natZF_ig r
    have hr1ω : insert (natZF_ig.{u} r) (natZF_ig r) ∈ ZFSet.omega := hr1 ▸ natZF_ig_mem_omega _
    rcases upair_eq_iff_ig.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hx
      have h2 := unique_index_of_disjoint hdisj hmω hr1ω hmB hnB' hv hy
      rw [hr1] at h2
      obtain rfl := natZF_ig_injective h1; obtain rfl := natZF_ig_injective h2
      exact Or.inr (.inl rfl)
    · have h1 := unique_index_of_disjoint hdisj hkω hr1ω hkA hnB' hu hy
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hx
      rw [hr1] at h1
      obtain rfl := natZF_ig_injective h1; obtain rfl := natZF_ig_injective h2
      exact Or.inr (.inr rfl)
  · rcases upair_eq_iff_ig.mp hp with ⟨hut, _⟩ | ⟨_, hvt⟩
    · exact (g2Root_notMem_sUnion fam
        (hut ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hu⟩)).elim
    · exact (g2Root_notMem_sUnion fam
        (hvt ▸ ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨_, hmB⟩, hv⟩)).elim

/-- Properties of $G_2$ for a disjoint family `fam` of nonempty finite sets indexed by `ω`. -/
theorem g2_props (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅)
    (hfin : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → Finite ↥A)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅) :
    g2Verts fam ∈ M ∧ g2Edges M fam ∈ M ∧ IsZFGraph (g2Verts fam) (g2Edges M fam) ∧
      IsZFInfinite (g2Verts fam) ∧ IsZFLocallyFinite (g2Verts fam) (g2Edges M fam) ∧
      IsZFConnected (g2Verts fam) (g2Edges M fam) := by
  have hG : IsZFGraph (g2Verts fam) (g2Edges M fam) := isZFGraph_iff.mpr fun e he ↦ by
    rcases (mem_g2Edges.mp he).2 with
        ⟨_, _, A, hAR, _, x, hx, y, hy, hne_xy, rfl⟩ |
        ⟨n, hn, A, hAR, B, hBR, hnA, hnB, x, hx, y, hy, rfl⟩ |
        ⟨A, hAR, _, x, hx, rfl⟩
    · exact ⟨x, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩)),
        y, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩)), hne_xy, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
      have hne_xy : x ≠ y := fun hxy ↦ ZFSet.notMem_empty x
        (hdisj (natZF_ig k) (natZF_ig_mem_omega k) (insert (natZF_ig k) (natZF_ig k))
          (insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)) (ne_insert_self_zf _) A B hnA hnB ▸
          ZFSet.mem_inter.mpr ⟨hx, hxy ▸ hy⟩)
      exact ⟨x, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩)),
        y, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩)), hne_xy, rfl⟩
    · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
      exact ⟨g2Root fam, mem_g2Verts.mpr (.inl rfl), x, mem_g2Verts.mpr (.inr hxU),
        fun h ↦ g2Root_notMem_sUnion fam (h ▸ hxU), rfl⟩
  have hinf : IsZFInfinite (g2Verts fam) := by
    rw [isZFInfinite_iff]
    let pick : ℕ → ↥(g2Verts fam) := fun k ↦
      let A := Classical.choose (hfam.2 (natZF_ig k) (natZF_ig_mem_omega k))
      let hAk := (Classical.choose_spec (hfam.2 (natZF_ig k) (natZF_ig_mem_omega k))).1
      let hx := (ZFSet.eq_empty_or_nonempty A).resolve_left
        (hne (natZF_ig k) (natZF_ig_mem_omega k) A hAk)
      ⟨Classical.choose hx, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr
        ⟨A, mem_zfRange.mpr ⟨natZF_ig k, hAk⟩, Classical.choose_spec hx⟩))⟩
    refine Infinite.of_injective pick fun m n hmn ↦ ?_
    let Am := Classical.choose (hfam.2 (natZF_ig m) (natZF_ig_mem_omega m))
    let An := Classical.choose (hfam.2 (natZF_ig n) (natZF_ig_mem_omega n))
    have hmAm := (Classical.choose_spec (hfam.2 (natZF_ig m) (natZF_ig_mem_omega m))).1
    have hnAn := (Classical.choose_spec (hfam.2 (natZF_ig n) (natZF_ig_mem_omega n))).1
    have hx_m : (pick m).1 ∈ Am := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty Am).resolve_left
        (hne (natZF_ig m) (natZF_ig_mem_omega m) Am hmAm))
    have hx_n : (pick n).1 ∈ An := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty An).resolve_left
        (hne (natZF_ig n) (natZF_ig_mem_omega n) An hnAn))
    exact natZF_ig_injective (unique_index_of_disjoint hdisj
      (natZF_ig_mem_omega m) (natZF_ig_mem_omega n) hmAm hnAn hx_m
      (congrArg Subtype.val hmn ▸ hx_n))
  have hlf : IsZFLocallyFinite (g2Verts fam) (g2Edges M fam) := by
    rw [isZFLocallyFinite_iff]; intro v
    rcases mem_g2Verts.mp v.2 with hvt | hvU
    · obtain ⟨A₀, h0A₀, _⟩ := hfam.2 ∅ (empty_eq_natZF_ig_zero ▸ natZF_ig_mem_omega 0)
      refine finite_neighborSet_of_bound (hfin ∅ (empty_eq_natZF_ig_zero ▸ natZF_ig_mem_omega 0)
          A₀ h0A₀) fun w hadj ↦ ?_
      have he : ({g2Root fam, w.1} : ZFSet.{u}) ∈ g2Edges M fam :=
        hvt ▸ (zfSimpleGraph_adj.mp hadj).2
      rcases (mem_g2Edges.mp he).2 with
          ⟨_, _, A, hAR, _, x, hx, y, hy, _, hp⟩ |
          ⟨_, _, A, hAR, B, hBR, _, _, x, hx, y, hy, hp⟩ |
          ⟨A, _, h0A, x, hx, hp⟩
      · rcases upair_eq_iff_ig.mp hp with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (g2Root_notMem_sUnion fam
          (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, ‹_›⟩)).elim
      · rcases upair_eq_iff_ig.mp hp with ⟨h, _⟩ | ⟨h, _⟩
        · exact (g2Root_notMem_sUnion fam (h ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩)).elim
        · exact (g2Root_notMem_sUnion fam (h ▸ ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩)).elim
      · rcases upair_eq_iff_ig.mp hp with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact ((hfam.2 ∅ (empty_eq_natZF_ig_zero ▸ natZF_ig_mem_omega 0)).unique
            h0A h0A₀) ▸ hx
        · exact (g2Root_notMem_sUnion fam
            (h ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨∅, h0A⟩, hx⟩)).elim
    · obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp hvU
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      obtain ⟨A_succ, hsuccA, _⟩ := hfam.2 (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))
      have hfinA : Finite ↥A := hfin (natZF_ig k) (natZF_ig_mem_omega k) A hnA
      have hfinS : Finite ↥A_succ := hfin _ (natZF_ig_mem_omega (k + 1)) A_succ hsuccA
      let prev := Classical.choose (hfam.2 (natZF_ig (k - 1)) (natZF_ig_mem_omega (k - 1)))
      have hprevA : ZFSet.pair (natZF_ig (k - 1)) prev ∈ fam :=
        (Classical.choose_spec (hfam.2 (natZF_ig (k - 1)) (natZF_ig_mem_omega (k - 1)))).1
      have hfinP : Finite ↥prev := hfin _ (natZF_ig_mem_omega (k - 1)) prev hprevA
      refine finite_neighborSet_of_bound
        (finite_insert_set (g2Root fam) (finite_union_set (finite_union_set hfinA hfinS) hfinP))
        fun w hadj ↦ ?_
      rcases mem_g2Verts.mp w.2 with hwt | hwU
      · exact ZFSet.mem_insert_iff.mpr (.inl hwt)
      · obtain ⟨B, hBR, hwB⟩ := ZFSet.mem_sUnion.mp hwU
        obtain ⟨m, hmB⟩ := mem_zfRange.mp hBR
        obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hmB)).1
        rcases g2_adj_cases hdisj (zfSimpleGraph_adj.mp hadj).2 hnA hmB hvA hwB with
            rfl | rfl | hkEq
        · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
            (.inl (((hfam.2 (natZF_ig k) (natZF_ig_mem_omega k)).unique hmB hnA) ▸ hwB)))))
        · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
            (.inr (((hfam.2 (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))).unique
              hmB hsuccA) ▸ hwB)))))
        · subst hkEq
          exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inr
            (((hfam.2 (natZF_ig r) (natZF_ig_mem_omega r)).unique hmB
              (by simpa using hprevA)) ▸ hwB)))
  have hconn : IsZFConnected (g2Verts fam) (g2Edges M fam) := by
    let tV : ↥(g2Verts fam) := ⟨g2Root fam, mem_g2Verts.mpr (.inl rfl)⟩
    have hreach_k : ∀ k : ℕ, ∀ A x, (hkA : ZFSet.pair (natZF_ig k) A ∈ fam) → (hx : x ∈ A) →
        (zfSimpleGraph (g2Verts fam) (g2Edges M fam)).Reachable
          ⟨x, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hx⟩))⟩
          tV := by
      intro k; induction k with
      | zero =>
        intro A x h0A hx
        have hxV : x ∈ g2Verts fam :=
          mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, h0A⟩, hx⟩))
        have hadj : (zfSimpleGraph (g2Verts fam) (g2Edges M fam)).Adj ⟨x, hxV⟩ tV :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ g2Root_notMem_sUnion fam
            ((show g2Root fam = x from (congrArg Subtype.val h).symm) ▸
              ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, h0A⟩, hx⟩),
            upair_comm_ig _ _ ▸ g2_mem_edges_root hM hfamM (empty_eq_natZF_ig_zero ▸ h0A) hx⟩
        exact hadj.reachable
      | succ k ih =>
        intro B y hk1B hy
        obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) (natZF_ig_mem_omega k)
        obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left
          (hne (natZF_ig k) (natZF_ig_mem_omega k) A hkA)
        have hstep : (zfSimpleGraph (g2Verts fam) (g2Edges M fam)).Adj
            ⟨y, mem_g2Verts.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨_, hk1B⟩, hy⟩))⟩
            ⟨x, mem_g2Verts.mpr (.inr
              (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hxA⟩))⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hyx : y = x := congrArg Subtype.val h
            exact ZFSet.notMem_empty y (hdisj (natZF_ig k)
              (natZF_ig_mem_omega k) (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))
              (fun heq ↦ by have := natZF_ig_injective heq; omega) A B hkA hk1B ▸
              ZFSet.mem_inter.mpr ⟨hyx.symm ▸ hxA, hy⟩),
            upair_comm_ig _ _ ▸ g2_mem_edges_step hM hfamM (natZF_ig_mem_omega k) hkA
              ((insert_natZF_ig k).symm ▸ hk1B) hxA hy⟩
        exact hstep.reachable.trans (ih A x hkA hxA)
    have hreach : ∀ v : ↥(g2Verts fam),
        (zfSimpleGraph (g2Verts fam) (g2Edges M fam)).Reachable v tV := fun v ↦ by
      rcases mem_g2Verts.mp v.2 with hvt | hvU
      · exact (Subtype.ext hvt : v = tV) ▸ .refl _
      · obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp hvU
        obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
        exact hreach_k k A v.1 hnA hvA
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨tV⟩⟩
  exact ⟨g2Verts_mem hM hfamM, g2Edges_mem hM hfamM, hG, hinf, hlf, hconn⟩

/-! ### 3. The Graph $G_2^1$ -/

/-- Vertex set of $G_2^1$ obtained from $G_2$ by removing `g2Root fam`. -/
noncomputable def g21Verts (fam : ZFSet.{u}) : ZFSet.{u} := (zfRange fam).sUnion
theorem g21Verts_def (fam : ZFSet.{u}) : g21Verts fam = (zfRange fam).sUnion := by rfl
@[simp, grind =] theorem mem_g21Verts : z ∈ g21Verts fam ↔ z ∈ (zfRange fam).sUnion := by rfl

/-- Edge set of $G_2^1$ in `M` (`G_2` with `g2Root fam` and its incident edges removed). -/
noncomputable def g21Edges (M : ZFClass.{u}) (fam : ZFSet.{u}) : ZFSet.{u} :=
  ((g21Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y})
theorem g21Edges_def (M : ZFClass.{u}) (fam : ZFSet.{u}) : g21Edges M fam =
    ((g21Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y}) := by rfl

@[simp, grind =] theorem mem_g21Edges : e ∈ g21Edges M fam ↔
    e ∈ (g21Verts fam).powerset.sep (· ∈ M) ∧
    ((∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = {x, y}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ZFSet.pair (insert n n) B ∈ fam ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y})) := by
  rw [g21Edges_def, ZFSet.mem_sep]

private lemma g21_upair_mem_powerset (hM : M.IsZFModel) (hVM : g21Verts fam ∈ M)
    {u v : ZFSet.{u}} (hu : u ∈ g21Verts fam) (hv : v ∈ g21Verts fam) :
    ({u, v} : ZFSet.{u}) ∈ (g21Verts fam).powerset.sep (· ∈ M) :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hVM hu)
      (hM.isTransitiveClass.mem_of_mem hVM hv)⟩

theorem g21Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g21Verts fam ∈ M :=
  hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM)

theorem g21Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g21Edges M fam ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hPM : (g21Verts fam).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (g21Verts_mem hM hfamM)
  rw [g21Edges_def]
  exact sep_mem_isDef_ig hM hPM <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 1).bex htr <|
        ((dtVar 1).eq (dtVar 0)).not.and ((dtVar 4).eq ((dtVar 1).upair hM (dtVar 0)))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 2).pair hM (dtVar 1)).mem (dtConst hfamM)).and <|
      ((((dtVar 2).succ hM).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 1).bex htr <| (dtVar 1).bex htr <|
        (dtVar 5).eq ((dtVar 1).upair hM (dtVar 0)))

theorem g21_mem_edges_within (hM : M.IsZFModel) (hfamM : fam ∈ M)
    {n A x y : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hnA : ZFSet.pair n A ∈ fam)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : ({x, y} : ZFSet.{u}) ∈ g21Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
  have hxV : x ∈ g21Verts fam := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
  have hyV : y ∈ g21Verts fam := ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩
  exact mem_g21Edges.mpr ⟨g21_upair_mem_powerset hM (g21Verts_mem hM hfamM) hxV hyV,
    Or.inl ⟨n, hn, A, hAR, hnA, x, hx, y, hy, hne, rfl⟩⟩

theorem g21_mem_edges_step (hM : M.IsZFModel) (hfamM : fam ∈ M)
    {n A B x y : ZFSet.{u}} (hn : n ∈ ZFSet.omega)
    (hnA : ZFSet.pair n A ∈ fam) (hnB : ZFSet.pair (insert n n) B ∈ fam)
    (hx : x ∈ A) (hy : y ∈ B) : ({x, y} : ZFSet.{u}) ∈ g21Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
  have hBR : B ∈ zfRange fam := mem_zfRange.mpr ⟨insert n n, hnB⟩
  have hxV : x ∈ g21Verts fam := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
  have hyV : y ∈ g21Verts fam := ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩
  exact mem_g21Edges.mpr ⟨g21_upair_mem_powerset hM (g21Verts_mem hM hfamM) hxV hyV,
    Or.inr ⟨n, hn, A, hAR, B, hBR, hnA, hnB, x, hx, y, hy, rfl⟩⟩

theorem g21_adj_cases
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    {u v A B : ZFSet.{u}} {k m : ℕ}
    (huv : ({u, v} : ZFSet.{u}) ∈ g21Edges M fam)
    (hkA : ZFSet.pair (k : Ordinal.{u}).toZFSet A ∈ fam)
    (hmB : ZFSet.pair (m : Ordinal.{u}).toZFSet B ∈ fam)
    (hu : u ∈ A) (hv : v ∈ B) :
    k = m ∨ m = k + 1 ∨ k = m + 1 := by
  have hkω : natZF_ig.{u} k ∈ ZFSet.omega := natZF_ig_mem_omega k
  have hmω : natZF_ig.{u} m ∈ ZFSet.omega := natZF_ig_mem_omega m
  rcases (mem_g21Edges.mp huv).2 with
      ⟨n, hn, A', _, hnA', x, hx, y, hy, _, hp⟩ |
      ⟨n, hn, A', _, B', _, hnA', hnB', x, hx, y, hy, hp⟩
  · rcases upair_eq_iff_ig.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hx
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hy
      exact Or.inl (natZF_ig_injective (h1.trans h2.symm))
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hy
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hx
      exact Or.inl (natZF_ig_injective (h1.trans h2.symm))
  · obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
    have hr1 : insert (natZF_ig.{u} r) (natZF_ig r) = natZF_ig (r + 1) := insert_natZF_ig r
    have hr1ω : insert (natZF_ig.{u} r) (natZF_ig r) ∈ ZFSet.omega := hr1 ▸ natZF_ig_mem_omega _
    rcases upair_eq_iff_ig.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := unique_index_of_disjoint hdisj hkω hn hkA hnA' hu hx
      have h2 := unique_index_of_disjoint hdisj hmω hr1ω hmB hnB' hv hy
      rw [hr1] at h2
      obtain rfl := natZF_ig_injective h1; obtain rfl := natZF_ig_injective h2
      exact Or.inr (.inl rfl)
    · have h1 := unique_index_of_disjoint hdisj hkω hr1ω hkA hnB' hu hy
      have h2 := unique_index_of_disjoint hdisj hmω hn hmB hnA' hv hx
      rw [hr1] at h1
      obtain rfl := natZF_ig_injective h1; obtain rfl := natZF_ig_injective h2
      exact Or.inr (.inr rfl)

/-- Properties of $G_2^1$ for a disjoint family `fam` of nonempty finite sets indexed by `ω`. -/
theorem g21_props (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅)
    (hfin : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → Finite ↥A)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅) :
    g21Verts fam ∈ M ∧ g21Edges M fam ∈ M ∧ IsZFGraph (g21Verts fam) (g21Edges M fam) ∧
      IsZFInfinite (g21Verts fam) ∧ IsZFLocallyFinite (g21Verts fam) (g21Edges M fam) ∧
      IsZFConnected (g21Verts fam) (g21Edges M fam) := by
  have hG : IsZFGraph (g21Verts fam) (g21Edges M fam) := isZFGraph_iff.mpr fun e he ↦ by
    rcases (mem_g21Edges.mp he).2 with
        ⟨_, _, A, hAR, _, x, hx, y, hy, hne_xy, rfl⟩ |
        ⟨n, hn, A, hAR, B, hBR, hnA, hnB, x, hx, y, hy, rfl⟩
    · exact ⟨x, ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩,
        y, ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩, hne_xy, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
      have hne_xy : x ≠ y := fun hxy ↦ ZFSet.notMem_empty x
        (hdisj (natZF_ig k) (natZF_ig_mem_omega k) (insert (natZF_ig k) (natZF_ig k))
          (insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)) (ne_insert_self_zf _) A B hnA hnB ▸
          ZFSet.mem_inter.mpr ⟨hx, hxy ▸ hy⟩)
      exact ⟨x, ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩,
        y, ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩, hne_xy, rfl⟩
  have hinf : IsZFInfinite (g21Verts fam) := by
    rw [isZFInfinite_iff]
    let pick : ℕ → ↥(g21Verts fam) := fun k ↦
      let A := Classical.choose (hfam.2 (natZF_ig k) (natZF_ig_mem_omega k))
      let hAk := (Classical.choose_spec (hfam.2 (natZF_ig k) (natZF_ig_mem_omega k))).1
      let hx := (ZFSet.eq_empty_or_nonempty A).resolve_left
        (hne (natZF_ig k) (natZF_ig_mem_omega k) A hAk)
      ⟨Classical.choose hx, ZFSet.mem_sUnion.mpr
        ⟨A, mem_zfRange.mpr ⟨natZF_ig k, hAk⟩, Classical.choose_spec hx⟩⟩
    refine Infinite.of_injective pick fun m n hmn ↦ ?_
    let Am := Classical.choose (hfam.2 (natZF_ig m) (natZF_ig_mem_omega m))
    let An := Classical.choose (hfam.2 (natZF_ig n) (natZF_ig_mem_omega n))
    have hmAm := (Classical.choose_spec (hfam.2 (natZF_ig m) (natZF_ig_mem_omega m))).1
    have hnAn := (Classical.choose_spec (hfam.2 (natZF_ig n) (natZF_ig_mem_omega n))).1
    have hx_m : (pick m).1 ∈ Am := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty Am).resolve_left
        (hne (natZF_ig m) (natZF_ig_mem_omega m) Am hmAm))
    have hx_n : (pick n).1 ∈ An := Classical.choose_spec
      ((ZFSet.eq_empty_or_nonempty An).resolve_left
        (hne (natZF_ig n) (natZF_ig_mem_omega n) An hnAn))
    exact natZF_ig_injective (unique_index_of_disjoint hdisj
      (natZF_ig_mem_omega m) (natZF_ig_mem_omega n) hmAm hnAn hx_m
      (congrArg Subtype.val hmn ▸ hx_n))
  have hlf : IsZFLocallyFinite (g21Verts fam) (g21Edges M fam) := by
    rw [isZFLocallyFinite_iff]; intro v
    obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp v.2
    obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
    obtain ⟨A_succ, hsuccA, _⟩ := hfam.2 (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))
    have hfinA : Finite ↥A := hfin (natZF_ig k) (natZF_ig_mem_omega k) A hnA
    have hfinS : Finite ↥A_succ := hfin _ (natZF_ig_mem_omega (k + 1)) A_succ hsuccA
    let prev := Classical.choose (hfam.2 (natZF_ig (k - 1)) (natZF_ig_mem_omega (k - 1)))
    have hprevA : ZFSet.pair (natZF_ig (k - 1)) prev ∈ fam :=
      (Classical.choose_spec (hfam.2 (natZF_ig (k - 1)) (natZF_ig_mem_omega (k - 1)))).1
    have hfinP : Finite ↥prev := hfin _ (natZF_ig_mem_omega (k - 1)) prev hprevA
    refine finite_neighborSet_of_bound (finite_union_set (finite_union_set hfinA hfinS) hfinP)
      fun w hadj ↦ ?_
    obtain ⟨B, hBR, hwB⟩ := ZFSet.mem_sUnion.mp w.2
    obtain ⟨m, hmB⟩ := mem_zfRange.mp hBR
    obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hmB)).1
    rcases g21_adj_cases hdisj (zfSimpleGraph_adj.mp hadj).2 hnA hmB hvA hwB with
        rfl | rfl | hkEq
    · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
        (.inl (((hfam.2 (natZF_ig k) (natZF_ig_mem_omega k)).unique hmB hnA) ▸ hwB))))
    · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
        (.inr (((hfam.2 (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))).unique
          hmB hsuccA) ▸ hwB))))
    · subst hkEq
      exact ZFSet.mem_union.mpr (.inr
        (((hfam.2 (natZF_ig r) (natZF_ig_mem_omega r)).unique hmB
          (by simpa using hprevA)) ▸ hwB))
  have hconn : IsZFConnected (g21Verts fam) (g21Edges M fam) := by
    obtain ⟨A₀, h0A₀, _⟩ := hfam.2 (natZF_ig 0) (natZF_ig_mem_omega 0)
    obtain ⟨a₀, ha₀A₀⟩ := (ZFSet.eq_empty_or_nonempty A₀).resolve_left
      (hne (natZF_ig 0) (natZF_ig_mem_omega 0) A₀ h0A₀)
    let a₀V : ↥(g21Verts fam) :=
      ⟨a₀, ZFSet.mem_sUnion.mpr ⟨A₀, mem_zfRange.mpr ⟨_, h0A₀⟩, ha₀A₀⟩⟩
    have hreach_k : ∀ k : ℕ, ∀ A x, (hkA : ZFSet.pair (natZF_ig k) A ∈ fam) → (hx : x ∈ A) →
        (zfSimpleGraph (g21Verts fam) (g21Edges M fam)).Reachable
          ⟨x, ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hx⟩⟩ a₀V := by
      intro k; induction k with
      | zero =>
        intro A x h0A hx
        obtain rfl : A = A₀ := (hfam.2 (natZF_ig 0) (natZF_ig_mem_omega 0)).unique h0A h0A₀
        by_cases hxa : x = a₀
        · subst hxa; exact .refl _
        · exact (zfSimpleGraph_adj.mpr ⟨fun h ↦ hxa (congrArg Subtype.val h),
            g21_mem_edges_within hM hfamM (natZF_ig_mem_omega 0) h0A hx ha₀A₀ hxa⟩).reachable
      | succ k ih =>
        intro B y hk1B hy
        obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) (natZF_ig_mem_omega k)
        obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left
          (hne (natZF_ig k) (natZF_ig_mem_omega k) A hkA)
        have hstep : (zfSimpleGraph (g21Verts fam) (g21Edges M fam)).Adj
            ⟨y, ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨_, hk1B⟩, hy⟩⟩
            ⟨x, ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hxA⟩⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hyx : y = x := congrArg Subtype.val h
            exact ZFSet.notMem_empty y (hdisj (natZF_ig k)
              (natZF_ig_mem_omega k) (natZF_ig (k + 1)) (natZF_ig_mem_omega (k + 1))
              (fun heq ↦ by have := natZF_ig_injective heq; omega) A B hkA hk1B ▸
              ZFSet.mem_inter.mpr ⟨hyx.symm ▸ hxA, hy⟩),
            upair_comm_ig _ _ ▸ g21_mem_edges_step hM hfamM (natZF_ig_mem_omega k) hkA
              ((insert_natZF_ig k).symm ▸ hk1B) hxA hy⟩
        exact hstep.reachable.trans (ih A x hkA hxA)
    have hreach : ∀ v : ↥(g21Verts fam),
        (zfSimpleGraph (g21Verts fam) (g21Edges M fam)).Reachable v a₀V := fun v ↦ by
      obtain ⟨A, hAR, hvA⟩ := ZFSet.mem_sUnion.mp v.2
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      exact hreach_k k A v.1 hnA hvA
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨a₀V⟩⟩
  exact ⟨g21Verts_mem hM hfamM, g21Edges_mem hM hfamM, hG, hinf, hlf, hconn⟩

/-! ### 4. The Graph $G_3$ -/

/-- Spine vertex $t_i$ of $G_3$, outside `(zfRange fam).sUnion ∪ (zfRange famB).sUnion`. -/
noncomputable def g3Point (fam famB i : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ((zfRange fam).sUnion ∪ (zfRange famB).sUnion) i
theorem g3Point_def (fam famB i : ZFSet.{u}) :
    g3Point fam famB i = ZFSet.pair ((zfRange fam).sUnion ∪ (zfRange famB).sUnion) i := by rfl

@[simp, grind =] theorem g3Point_inj :
    g3Point fam famB i = g3Point fam famB j ↔ i = j :=
  ⟨fun h ↦ (ZFSet.pair_injective h).2, fun h ↦ h ▸ rfl⟩

theorem g3Point_notMem_sUnion (fam famB i : ZFSet.{u}) :
    g3Point fam famB i ∉ (zfRange fam).sUnion := fun h ↦
  pair_notMem_left ((zfRange fam).sUnion ∪ (zfRange famB).sUnion) i
    (ZFSet.mem_union.mpr (.inl h))

theorem g3Point_notMem_B_sUnion (fam famB i : ZFSet.{u}) :
    g3Point fam famB i ∉ (zfRange famB).sUnion := fun h ↦
  pair_notMem_left ((zfRange fam).sUnion ∪ (zfRange famB).sUnion) i
    (ZFSet.mem_union.mpr (.inr h))

/-- Spine set $T = \{t_i : i \in \omega\}$ of $G_3$. -/
noncomputable def g3TVerts (fam famB : ZFSet.{u}) : ZFSet.{u} :=
  ({((zfRange fam).sUnion ∪ (zfRange famB).sUnion)} : ZFSet.{u}).prod ZFSet.omega
theorem g3TVerts_def (fam famB : ZFSet.{u}) : g3TVerts fam famB =
    ({((zfRange fam).sUnion ∪ (zfRange famB).sUnion)} : ZFSet.{u}).prod ZFSet.omega := by rfl
@[simp, grind =] theorem mem_g3TVerts :
    z ∈ g3TVerts fam famB ↔ ∃ i ∈ ZFSet.omega, z = g3Point fam famB i := by
  rw [g3TVerts_def, ZFSet.mem_prod]
  exact ⟨fun ⟨_, hu, i, hi, hp⟩ ↦ ⟨i, hi, hp.trans (congrArg (ZFSet.pair · i)
      (ZFSet.mem_singleton.mp hu))⟩,
    fun ⟨i, hi, hp⟩ ↦ ⟨_, ZFSet.mem_singleton.mpr rfl, i, hi, hp⟩⟩

/-- Vertex set of $G_3$. -/
noncomputable def g3Verts (fam famB : ZFSet.{u}) : ZFSet.{u} :=
  (zfRange fam).sUnion ∪ (zfRange famB).sUnion ∪ g3TVerts fam famB
theorem g3Verts_def (fam famB : ZFSet.{u}) : g3Verts fam famB =
    (zfRange fam).sUnion ∪ (zfRange famB).sUnion ∪ g3TVerts fam famB := by rfl
@[simp, grind =] theorem mem_g3Verts : z ∈ g3Verts fam famB ↔
    z ∈ (zfRange fam).sUnion ∨ z ∈ (zfRange famB).sUnion ∨ z ∈ g3TVerts fam famB := by
  simp [g3Verts_def, ZFSet.mem_union, or_assoc]

/-- Edge set of $G_3$ in `M`. -/
noncomputable def g3Edges (M : ZFClass.{u}) (fam famB : ZFSet.{u}) : ZFSet.{u} :=
  ((g3Verts fam famB).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ i ∈ ZFSet.omega, e = {g3Point fam famB i, g3Point fam famB (insert i i)}) ∨
    (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair i A ∈ fam ∧
      ∃ x ∈ A, e = {g3Point fam famB i, x}) ∨
    (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange famB,
      ZFSet.pair i A ∈ fam ∧ ZFSet.pair i B ∈ famB ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y})
theorem g3Edges_def (M : ZFClass.{u}) (fam famB : ZFSet.{u}) : g3Edges M fam famB =
    ((g3Verts fam famB).powerset.sep (· ∈ M)).sep fun e ↦
      (∃ i ∈ ZFSet.omega, e = {g3Point fam famB i, g3Point fam famB (insert i i)}) ∨
      (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair i A ∈ fam ∧
        ∃ x ∈ A, e = {g3Point fam famB i, x}) ∨
      (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange famB,
        ZFSet.pair i A ∈ fam ∧ ZFSet.pair i B ∈ famB ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y}) := by rfl

@[simp, grind =] theorem mem_g3Edges : e ∈ g3Edges M fam famB ↔
    e ∈ (g3Verts fam famB).powerset.sep (· ∈ M) ∧
    ((∃ i ∈ ZFSet.omega, e = {g3Point fam famB i, g3Point fam famB (insert i i)}) ∨
    (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair i A ∈ fam ∧
      ∃ x ∈ A, e = {g3Point fam famB i, x}) ∨
    (∃ i ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ∃ B ∈ zfRange famB,
      ZFSet.pair i A ∈ fam ∧ ZFSet.pair i B ∈ famB ∧ ∃ x ∈ A, ∃ y ∈ B, e = {x, y})) := by
  rw [g3Edges_def, ZFSet.mem_sep]

private lemma g3_upair_mem_powerset (hM : M.IsZFModel) (hVM : g3Verts fam famB ∈ M)
    {u v : ZFSet.{u}} (hu : u ∈ g3Verts fam famB) (hv : v ∈ g3Verts fam famB) :
    ({u, v} : ZFSet.{u}) ∈ (g3Verts fam famB).powerset.sep (· ∈ M) :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hVM hu)
      (hM.isTransitiveClass.mem_of_mem hVM hv)⟩

theorem g3Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfamBM : famB ∈ M) :
    g3Verts fam famB ∈ M :=
  let hrud := hM.isRudimentaryClosed
  let hABM := hrud.union_mem (hrud.sUnion_mem (zfRange_mem hM hfamM))
    (hrud.sUnion_mem (zfRange_mem hM hfamBM))
  hrud.union_mem hABM (hrud.prod_mem (hrud.singleton_mem hABM) hrud.omega_mem)

theorem g3Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfamBM : famB ∈ M) :
    g3Edges M fam famB ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hrfBM : zfRange famB ∈ M := zfRange_mem hM hfamBM
  have hABM : (zfRange fam).sUnion ∪ (zfRange famB).sUnion ∈ M :=
    hrud.union_mem (hrud.sUnion_mem hrfM) (hrud.sUnion_mem hrfBM)
  have hPM : (g3Verts fam famB).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (g3Verts_mem hM hfamM hfamBM)
  rw [g3Edges_def]
  exact sep_mem_isDef_ig hM hPM <|
    ((dtConst hrud.omega_mem).bex htr <| (dtVar 1).eq
      (((dtConst hABM).pair hM (dtVar 0)).upair hM
        ((dtConst hABM).pair hM ((dtVar 0).succ hM)))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <|
        (dtVar 3).eq (((dtConst hABM).pair hM (dtVar 2)).upair hM (dtVar 0))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <| (dtConst hrfBM).bex htr <|
      (((dtVar 2).pair hM (dtVar 1)).mem (dtConst hfamM)).and <|
      (((dtVar 2).pair hM (dtVar 0)).mem (dtConst hfamBM)).and <|
      (dtVar 1).bex htr <| (dtVar 1).bex htr <|
        (dtVar 5).eq ((dtVar 1).upair hM (dtVar 0)))

theorem g3_mem_edges_t_step (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfamBM : famB ∈ M)
    (hi : i ∈ ZFSet.omega) :
    ({g3Point fam famB i, g3Point fam famB (insert i i)} : ZFSet.{u}) ∈ g3Edges M fam famB := by
  obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hi
  have hi' : insert (natZF_ig.{u} k) (natZF_ig k) ∈ ZFSet.omega :=
    insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)
  have huV : g3Point fam famB (natZF_ig k) ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hi, rfl⟩)))
  have hvV : g3Point fam famB (insert (natZF_ig k) (natZF_ig k)) ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hi', rfl⟩)))
  exact mem_g3Edges.mpr
    ⟨g3_upair_mem_powerset hM (g3Verts_mem hM hfamM hfamBM) huV hvV, Or.inl ⟨_, hi, rfl⟩⟩

theorem g3_mem_edges_t_A (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfamBM : famB ∈ M)
    {A : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam) (hx : x ∈ A) :
    ({g3Point fam famB i, x} : ZFSet.{u}) ∈ g3Edges M fam famB := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have huV : g3Point fam famB i ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨i, hi, rfl⟩)))
  have hvV : x ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  exact mem_g3Edges.mpr ⟨g3_upair_mem_powerset hM (g3Verts_mem hM hfamM hfamBM) huV hvV,
    Or.inr (.inl ⟨i, hi, A, hAR, hiA, x, hx, rfl⟩)⟩

theorem g3_mem_edges_A_B (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfamBM : famB ∈ M)
    {A B : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam)
    (hiB : ZFSet.pair i B ∈ famB) (hx : x ∈ A) (hy : y ∈ B) :
    ({x, y} : ZFSet.{u}) ∈ g3Edges M fam famB := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have hBR : B ∈ zfRange famB := mem_zfRange.mpr ⟨i, hiB⟩
  have huV : x ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  have hvV : y ∈ g3Verts fam famB :=
    mem_g3Verts.mpr (.inr (.inl (ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩)))
  exact mem_g3Edges.mpr ⟨g3_upair_mem_powerset hM (g3Verts_mem hM hfamM hfamBM) huV hvV,
    Or.inr (.inr ⟨i, hi, A, hAR, B, hBR, hiA, hiB, x, hx, y, hy, rfl⟩)⟩

theorem g3_B_nbr_mem_A (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hdisjB : (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅)
    (hpdisjB : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ B₁ B₂,
      ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅)
    {A B b u v : ZFSet.{u}} (hi : i ∈ ZFSet.omega)
    (hiA : ZFSet.pair i A ∈ fam) (hiB : ZFSet.pair i B ∈ famB) (hbB : b ∈ B)
    (huv : ({u, v} : ZFSet.{u}) ∈ g3Edges M fam famB) (hbuv : b ∈ ({u, v} : ZFSet.{u})) :
    ∃ a ∈ A, ({u, v} : ZFSet.{u}) = {a, b} := by
  have hbU : b ∈ (zfRange famB).sUnion := ZFSet.mem_sUnion.mpr ⟨B, mem_zfRange.mpr ⟨i, hiB⟩, hbB⟩
  rcases (mem_g3Edges.mp huv).2 with
      ⟨j, _, hp⟩ | ⟨j, _, A', hA'R, _, x, hx, hp⟩ |
      ⟨j, hj, A', _, B', _, hjA', hjB', x, hx, y, hy, hp⟩
  · rw [hp] at hbuv
    rcases ZFSet.mem_insert_iff.mp hbuv with rfl | h
    · exact (g3Point_notMem_B_sUnion fam famB j hbU).elim
    · exact (g3Point_notMem_B_sUnion fam famB (insert j j)
        ((ZFSet.mem_singleton.mp h) ▸ hbU)).elim
  · rw [hp] at hbuv
    rcases ZFSet.mem_insert_iff.mp hbuv with rfl | h
    · exact (g3Point_notMem_B_sUnion fam famB j hbU).elim
    · exact (ZFSet.notMem_empty b (hdisjB ▸ ZFSet.mem_inter.mpr ⟨hbU,
        ZFSet.mem_sUnion.mpr ⟨A', hA'R, (ZFSet.mem_singleton.mp h) ▸ hx⟩⟩)).elim
  · rw [hp] at hbuv
    rcases ZFSet.mem_insert_iff.mp hbuv with rfl | h
    · exact (ZFSet.notMem_empty b (hdisjB ▸ ZFSet.mem_inter.mpr ⟨hbU,
        ZFSet.mem_sUnion.mpr ⟨A', mem_zfRange.mpr ⟨j, hjA'⟩, hx⟩⟩)).elim
    · obtain rfl : b = y := ZFSet.mem_singleton.mp h
      obtain rfl := unique_index_of_disjoint hpdisjB hi hj hiB hjB' hbB hy
      obtain rfl : A' = A := (hfam.2 i hi).unique hjA' hiA
      exact ⟨x, hx, hp⟩

/-- Properties of $G_3$ for a disjoint family `fam` and Delhommé–Morillon family `famB`. -/
theorem g3_props (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfamBM : famB ∈ M) (hfB : ZFSet.IsFunc ZFSet.omega (zfRange famB) famB)
    (hdisjB : (zfRange famB).sUnion ∩ (zfRange fam).sUnion = ∅)
    (hpdisjB : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ B₁ B₂,
      ZFSet.pair i B₁ ∈ famB → ZFSet.pair j B₂ ∈ famB → B₁ ∩ B₂ = ∅)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hBfin : ∀ i ∈ ZFSet.omega, ∀ B, ZFSet.pair i B ∈ famB → Finite ↥B)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅) :
    g3Verts fam famB ∈ M ∧ g3Edges M fam famB ∈ M ∧
      IsZFGraph (g3Verts fam famB) (g3Edges M fam famB) ∧
      IsZFInfinite (g3Verts fam famB) ∧
      IsZFLocallyFinite (g3Verts fam famB) (g3Edges M fam famB) ∧
      IsZFConnected (g3Verts fam famB) (g3Edges M fam famB) := by
  have hAB_disj : ∀ {a b}, a ∈ (zfRange fam).sUnion → b ∈ (zfRange famB).sUnion → a ≠ b :=
    fun {a b} ha hb heq ↦ ZFSet.notMem_empty b (hdisjB ▸ ZFSet.mem_inter.mpr ⟨hb, heq ▸ ha⟩)
  have hG : IsZFGraph (g3Verts fam famB) (g3Edges M fam famB) := isZFGraph_iff.mpr fun e he ↦ by
    rcases (mem_g3Edges.mp he).2 with
        ⟨n, hn, rfl⟩ | ⟨n, hn, A, hAR, _, x, hx, rfl⟩ |
        ⟨n, hn, A, hAR, B, hBR, _, _, x, hx, y, hy, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
      have hi' : insert (natZF_ig.{u} k) (natZF_ig k) ∈ ZFSet.omega :=
        insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)
      exact ⟨g3Point fam famB (natZF_ig k),
          mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hn, rfl⟩))),
        g3Point fam famB (insert (natZF_ig k) (natZF_ig k)),
          mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hi', rfl⟩))),
        fun h ↦ ne_insert_self_zf _ (g3Point_inj.mp h), rfl⟩
    · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
      exact ⟨g3Point fam famB n, mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hn, rfl⟩))),
        x, mem_g3Verts.mpr (.inl hxU), fun h ↦ g3Point_notMem_sUnion fam famB n (h ▸ hxU), rfl⟩
    · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
      have hyU := ZFSet.mem_sUnion.mpr ⟨B, hBR, hy⟩
      exact ⟨x, mem_g3Verts.mpr (.inl hxU), y, mem_g3Verts.mpr (.inr (.inl hyU)),
        hAB_disj hxU hyU, rfl⟩
  have hinf : IsZFInfinite (g3Verts fam famB) := by
    rw [isZFInfinite_iff]
    refine Infinite.of_injective
      (fun k : ℕ ↦ (⟨g3Point fam famB (natZF_ig k),
        mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))⟩ :
          ↥(g3Verts fam famB)))
      fun m n h ↦ natZF_ig_injective (g3Point_inj.mp (congrArg Subtype.val h))
  have hlf : IsZFLocallyFinite (g3Verts fam famB) (g3Edges M fam famB) := by
    rw [isZFLocallyFinite_iff]; intro v
    rcases mem_g3Verts.mp v.2 with hvA | hvB | hvT
    · obtain ⟨A, hAR, hvA'⟩ := ZFSet.mem_sUnion.mp hvA
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      obtain ⟨B, hnB, _⟩ := hfB.2 n hnω
      refine finite_neighborSet_of_bound
        (finite_insert_set (g3Point fam famB n) (hBfin n hnω B hnB)) fun w hadj ↦ ?_
      have hwv : w.1 ∈ ({v.1, w.1} : ZFSet.{u}) := ZFSet.mem_insert_of_mem _
        (ZFSet.mem_singleton.mpr rfl)
      have hv_in : v.1 ∈ ({v.1, w.1} : ZFSet.{u}) := ZFSet.mem_insert _ _
      rcases (mem_g3Edges.mp (zfSimpleGraph_adj.mp hadj).2).2 with
          ⟨j, _, hp⟩ | ⟨j, hj, A', _, hjA', x, hx, hp⟩ |
          ⟨j, hj, A', _, B', _, hjA', hjB', x, hx, y, hy, hp⟩
      · rw [hp] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · exact (g3Point_notMem_sUnion fam famB j (h ▸ hvA)).elim
        · exact (g3Point_notMem_sUnion fam famB (insert j j)
            ((ZFSet.mem_singleton.mp h) ▸ hvA)).elim
      · rw [hp] at hv_in hwv
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · exact (g3Point_notMem_sUnion fam famB j (h ▸ hvA)).elim
        · obtain rfl : v.1 = x := ZFSet.mem_singleton.mp h
          have hjEq := unique_index_of_disjoint hdisj hnω hj hnA hjA' hvA' hx
          rcases ZFSet.mem_insert_iff.mp hwv with h' | h'
          · exact ZFSet.mem_insert_iff.mpr
              (.inl (h'.trans (congrArg (g3Point fam famB) hjEq.symm)))
          · exact ((zfSimpleGraph_adj.mp hadj).1
              (Subtype.ext (ZFSet.mem_singleton.mp h').symm)).elim
      · rw [hp] at hv_in hwv
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · obtain rfl : v.1 = x := h
          have hjEq := unique_index_of_disjoint hdisj hnω hj hnA hjA' hvA' hx
          rcases ZFSet.mem_insert_iff.mp hwv with h' | h'
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext h'.symm)).elim
          · obtain rfl : w.1 = y := ZFSet.mem_singleton.mp h'
            exact ZFSet.mem_insert_of_mem _ (((hfB.2 n hnω).unique (hjEq ▸ hjB') hnB) ▸ hy)
        · exact (hAB_disj hvA (ZFSet.mem_sUnion.mpr ⟨B', mem_zfRange.mpr ⟨j, hjB'⟩,
            (ZFSet.mem_singleton.mp h) ▸ hy⟩) rfl).elim
    · obtain ⟨B, hBR, hvB'⟩ := ZFSet.mem_sUnion.mp hvB
      obtain ⟨n, hnB⟩ := mem_zfRange.mp hBR
      have hnω := (ZFSet.pair_mem_prod.mp (hfB.1 hnB)).1
      obtain ⟨A, hnA, _⟩ := hfam.2 n hnω
      refine finite_neighborSet_of_bound (hfin n hnω A hnA) fun w hadj ↦ ?_
      obtain ⟨a, haA, hp⟩ := g3_B_nbr_mem_A hfam hdisjB hpdisjB hnω hnA hnB hvB'
        (zfSimpleGraph_adj.mp hadj).2 (ZFSet.mem_insert _ _)
      rcases upair_eq_iff_ig.mp hp with ⟨_, hwv⟩ | ⟨_, hwa⟩
      · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext hwv.symm)).elim
      · exact hwa ▸ haA
    · obtain ⟨n, hnω, hvt⟩ := mem_g3TVerts.mp hvT
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
      obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) hnω
      refine finite_neighborSet_of_bound (finite_insert_set (g3Point fam famB (natZF_ig (k + 1)))
          (finite_insert_set (g3Point fam famB (natZF_ig (k - 1))) (hfin _ hnω A hkA)))
        fun w hadj ↦ ?_
      have hw_in : w.1 ∈ ({v.1, w.1} : ZFSet.{u}) :=
        ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
      have hv_in : v.1 ∈ ({v.1, w.1} : ZFSet.{u}) := ZFSet.mem_insert _ _
      rcases (mem_g3Edges.mp (zfSimpleGraph_adj.mp hadj).2).2 with
          ⟨j, hj, hp⟩ | ⟨j, hj, A', hA'R, hjA', x, hx, hp⟩ |
          ⟨j, _, A', hA'R, B', hB'R, _, _, x, hx, y, hy, hp⟩
      · obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp hj
        rw [hp] at hv_in hw_in; rw [hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · obtain rfl := natZF_ig_injective (g3Point_inj.mp h)
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans h'.symm))).elim
          · rw [ZFSet.mem_singleton.mp h', insert_natZF_ig k]
            exact ZFSet.mem_insert _ _
        · have hr1 : natZF_ig k = natZF_ig (r + 1) :=
            g3Point_inj.mp ((ZFSet.mem_singleton.mp h).trans (congrArg (g3Point fam famB)
              (insert_natZF_ig r)))
          have hkEq : r = k - 1 := by have := natZF_ig_injective hr1; omega
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · rw [h', hkEq]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _)
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans
              ((congrArg (g3Point fam famB) (hr1.trans (insert_natZF_ig r).symm)).trans
                (ZFSet.mem_singleton.mp h').symm)))).elim
      · rw [hp] at hv_in hw_in; rw [hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · obtain rfl := g3Point_inj.mp h
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans h'.symm))).elim
          · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _
              ((ZFSet.mem_singleton.mp h').symm ▸ ((hfam.2 _ hnω).unique hjA' hkA) ▸ hx))
        · exact (g3Point_notMem_sUnion fam famB (natZF_ig k)
            ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim
      · rw [hp, hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · exact (g3Point_notMem_sUnion fam famB (natZF_ig k)
            (h ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim
        · exact (g3Point_notMem_B_sUnion fam famB (natZF_ig k)
            ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨B', hB'R, hy⟩)).elim
  have hconn : IsZFConnected (g3Verts fam famB) (g3Edges M fam famB) := by
    let t0 : ↥(g3Verts fam famB) := ⟨g3Point fam famB (natZF_ig 0),
      mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, natZF_ig_mem_omega 0, rfl⟩)))⟩
    have hreach_t : ∀ k : ℕ, (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Reachable
        ⟨g3Point fam famB (natZF_ig k), mem_g3Verts.mpr (.inr (.inr
          (mem_g3TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))⟩ t0 := by
      intro k; induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hkV : g3Point fam famB (natZF_ig k) ∈ g3Verts fam famB :=
          mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))
        have hk1V : g3Point fam famB (natZF_ig (k + 1)) ∈ g3Verts fam famB :=
          mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, natZF_ig_mem_omega (k + 1), rfl⟩)))
        have hadj : (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Adj
            ⟨g3Point fam famB (natZF_ig (k + 1)), hk1V⟩
            ⟨g3Point fam famB (natZF_ig k), hkV⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have := natZF_ig_injective (g3Point_inj.mp (congrArg Subtype.val h)); omega,
            by dsimp only; rw [upair_comm_ig, ← insert_natZF_ig k]
               exact g3_mem_edges_t_step hM hfamM hfamBM (natZF_ig_mem_omega k)⟩
        exact hadj.reachable.trans ih
    have hreach : ∀ v : ↥(g3Verts fam famB),
        (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Reachable v t0 := fun v ↦ by
      rcases mem_g3Verts.mp v.2 with hvA | hvB | hvT
      · obtain ⟨A, hAR, hvA'⟩ := ZFSet.mem_sUnion.mp hvA
        obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
        have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        have hadj : (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Adj v
            ⟨g3Point fam famB (natZF_ig k),
              mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hvt : v.1 = g3Point fam famB (natZF_ig k) := congrArg Subtype.val h
            exact g3Point_notMem_sUnion fam famB (natZF_ig k) (hvt ▸ hvA),
            upair_comm_ig _ _ ▸ g3_mem_edges_t_A hM hfamM hfamBM hnω hnA hvA'⟩
        exact hadj.reachable.trans (hreach_t k)
      · obtain ⟨B, hBR, hvB'⟩ := ZFSet.mem_sUnion.mp hvB
        obtain ⟨n, hnB⟩ := mem_zfRange.mp hBR
        have hnω := (ZFSet.pair_mem_prod.mp (hfB.1 hnB)).1
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) hnω
        obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne _ hnω A hkA)
        have hxU := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hxA⟩
        have hadj1 : (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Adj v
            ⟨x, mem_g3Verts.mpr (.inl hxU)⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ (hAB_disj hxU hvB) (congrArg Subtype.val h).symm,
            upair_comm_ig _ _ ▸ g3_mem_edges_A_B hM hfamM hfamBM hnω hkA hnB hxA hvB'⟩
        have hadj2 : (zfSimpleGraph (g3Verts fam famB) (g3Edges M fam famB)).Adj
            ⟨x, mem_g3Verts.mpr (.inl hxU)⟩
            ⟨g3Point fam famB (natZF_ig k),
              mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hxt : x = g3Point fam famB (natZF_ig k) := congrArg Subtype.val h
            exact g3Point_notMem_sUnion fam famB (natZF_ig k) (hxt ▸ hxU),
            upair_comm_ig _ _ ▸ g3_mem_edges_t_A hM hfamM hfamBM hnω hkA hxA⟩
        exact hadj1.reachable.trans (hadj2.reachable.trans (hreach_t k))
      · obtain ⟨n, hnω, hvt⟩ := mem_g3TVerts.mp hvT
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        rw [show v = ⟨g3Point fam famB (natZF_ig k),
          mem_g3Verts.mpr (.inr (.inr (mem_g3TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ from Subtype.ext hvt]
        exact hreach_t k
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨t0⟩⟩
  exact ⟨g3Verts_mem hM hfamM hfamBM, g3Edges_mem hM hfamM hfamBM, hG, hinf, hlf, hconn⟩

/-! ### 5. The Graph $G_4$ -/

/-- Spine vertex $t_n$ of $G_4$, disjoint from `(zfRange fam).sUnion` and `g4RPoint`. -/
noncomputable def g4TPoint (fam n : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (zfRange fam).sUnion (ZFSet.pair ∅ n)
theorem g4TPoint_def (fam n : ZFSet.{u}) :
    g4TPoint fam n = ZFSet.pair (zfRange fam).sUnion (ZFSet.pair ∅ n) := by rfl

/-- Pendant vertex $r_n$ of $G_4$, disjoint from `(zfRange fam).sUnion` and `g4TPoint`. -/
noncomputable def g4RPoint (fam n : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (zfRange fam).sUnion (ZFSet.pair {∅} n)
theorem g4RPoint_def (fam n : ZFSet.{u}) :
    g4RPoint fam n = ZFSet.pair (zfRange fam).sUnion (ZFSet.pair {∅} n) := by rfl

@[simp, grind =] theorem g4TPoint_inj : g4TPoint fam i = g4TPoint fam j ↔ i = j :=
  ⟨fun h ↦ (ZFSet.pair_injective (ZFSet.pair_injective h).2).2, fun h ↦ h ▸ rfl⟩

@[simp, grind =] theorem g4RPoint_inj : g4RPoint fam i = g4RPoint fam j ↔ i = j :=
  ⟨fun h ↦ (ZFSet.pair_injective (ZFSet.pair_injective h).2).2, fun h ↦ h ▸ rfl⟩

theorem g4TPoint_ne_g4RPoint (fam i j : ZFSet.{u}) : g4TPoint fam i ≠ g4RPoint fam j := fun h ↦ by
  have heq : (∅ : ZFSet.{u}) = {∅} := (ZFSet.pair_injective (ZFSet.pair_injective h).2).1
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← heq] at hm; exact ZFSet.notMem_empty ∅ hm

theorem g4TPoint_notMem_sUnion (fam n : ZFSet.{u}) :
    g4TPoint fam n ∉ (zfRange fam).sUnion := pair_notMem_left (zfRange fam).sUnion _

theorem g4RPoint_notMem_sUnion (fam n : ZFSet.{u}) :
    g4RPoint fam n ∉ (zfRange fam).sUnion := pair_notMem_left (zfRange fam).sUnion _

/-- Spine set $T = \{t_n : n \in \omega\}$ of $G_4$. -/
noncomputable def g4TVerts (fam : ZFSet.{u}) : ZFSet.{u} :=
  ({(zfRange fam).sUnion} : ZFSet.{u}).prod (({∅} : ZFSet.{u}).prod ZFSet.omega)
theorem g4TVerts_def (fam : ZFSet.{u}) : g4TVerts fam =
    ({(zfRange fam).sUnion} : ZFSet.{u}).prod (({∅} : ZFSet.{u}).prod ZFSet.omega) := by rfl
@[simp, grind =] theorem mem_g4TVerts :
    z ∈ g4TVerts fam ↔ ∃ n ∈ ZFSet.omega, z = g4TPoint fam n := by
  rw [g4TVerts_def, ZFSet.mem_prod]
  refine ⟨fun ⟨_, hu, _, hq, hp⟩ ↦ ?_, fun ⟨n, hn, hp⟩ ↦
      ⟨_, ZFSet.mem_singleton.mpr rfl, _, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_singleton.mpr rfl, hn⟩, hp⟩⟩
  obtain ⟨_, ha, n, hn, hq'⟩ := ZFSet.mem_prod.mp hq
  exact ⟨n, hn, hp.trans (congrArg₂ ZFSet.pair (ZFSet.mem_singleton.mp hu)
    (hq'.trans (congrArg (ZFSet.pair · n) (ZFSet.mem_singleton.mp ha))))⟩

/-- Pendant set $R = \{r_n : n \in \omega\}$ of $G_4$. -/
noncomputable def g4RVerts (fam : ZFSet.{u}) : ZFSet.{u} :=
  ({(zfRange fam).sUnion} : ZFSet.{u}).prod (({({∅} : ZFSet.{u})} : ZFSet.{u}).prod ZFSet.omega)
theorem g4RVerts_def (fam : ZFSet.{u}) : g4RVerts fam =
    ({(zfRange fam).sUnion} : ZFSet.{u}).prod
      (({({∅} : ZFSet.{u})} : ZFSet.{u}).prod ZFSet.omega) := by rfl
@[simp, grind =] theorem mem_g4RVerts :
    z ∈ g4RVerts fam ↔ ∃ n ∈ ZFSet.omega, z = g4RPoint fam n := by
  rw [g4RVerts_def, ZFSet.mem_prod]
  refine ⟨fun ⟨_, hu, _, hq, hp⟩ ↦ ?_, fun ⟨n, hn, hp⟩ ↦
      ⟨_, ZFSet.mem_singleton.mpr rfl, _, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_singleton.mpr rfl, hn⟩, hp⟩⟩
  obtain ⟨_, ha, n, hn, hq'⟩ := ZFSet.mem_prod.mp hq
  exact ⟨n, hn, hp.trans (congrArg₂ ZFSet.pair (ZFSet.mem_singleton.mp hu)
    (hq'.trans (congrArg (ZFSet.pair · n) (ZFSet.mem_singleton.mp ha))))⟩

/-- Vertex set of $G_4$. -/
noncomputable def g4Verts (fam : ZFSet.{u}) : ZFSet.{u} :=
  (zfRange fam).sUnion ∪ g4RVerts fam ∪ g4TVerts fam
theorem g4Verts_def (fam : ZFSet.{u}) :
    g4Verts fam = (zfRange fam).sUnion ∪ g4RVerts fam ∪ g4TVerts fam := by rfl
@[simp, grind =] theorem mem_g4Verts : z ∈ g4Verts fam ↔
    z ∈ (zfRange fam).sUnion ∨ z ∈ g4RVerts fam ∨ z ∈ g4TVerts fam := by
  simp [g4Verts_def, ZFSet.mem_union, or_assoc]

/-- Edge set of $G_4$ in `M`. -/
noncomputable def g4Edges (M : ZFClass.{u}) (fam : ZFSet.{u}) : ZFSet.{u} :=
  ((g4Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
    (∃ n ∈ ZFSet.omega, e = {g4TPoint fam n, g4TPoint fam (insert n n)}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, e = {g4TPoint fam n, x}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, e = {g4RPoint fam n, x})
theorem g4Edges_def (M : ZFClass.{u}) (fam : ZFSet.{u}) : g4Edges M fam =
    ((g4Verts fam).powerset.sep (· ∈ M)).sep fun e ↦
      (∃ n ∈ ZFSet.omega, e = {g4TPoint fam n, g4TPoint fam (insert n n)}) ∨
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, e = {g4TPoint fam n, x}) ∨
      (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
        ∃ x ∈ A, e = {g4RPoint fam n, x}) := by rfl

@[simp, grind =] theorem mem_g4Edges : e ∈ g4Edges M fam ↔
    e ∈ (g4Verts fam).powerset.sep (· ∈ M) ∧
    ((∃ n ∈ ZFSet.omega, e = {g4TPoint fam n, g4TPoint fam (insert n n)}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, e = {g4TPoint fam n, x}) ∨
    (∃ n ∈ ZFSet.omega, ∃ A ∈ zfRange fam, ZFSet.pair n A ∈ fam ∧
      ∃ x ∈ A, e = {g4RPoint fam n, x})) := by
  rw [g4Edges_def, ZFSet.mem_sep]

private lemma g4_upair_mem_powerset (hM : M.IsZFModel) (hVM : g4Verts fam ∈ M)
    {u v : ZFSet.{u}} (hu : u ∈ g4Verts fam) (hv : v ∈ g4Verts fam) :
    ({u, v} : ZFSet.{u}) ∈ (g4Verts fam).powerset.sep (· ∈ M) :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hz ↦
      (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hu) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hv),
    hM.isRudimentaryClosed.upair_mem (hM.isTransitiveClass.mem_of_mem hVM hu)
      (hM.isTransitiveClass.mem_of_mem hVM hv)⟩

theorem g4Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g4Verts fam ∈ M :=
  let hrud := hM.isRudimentaryClosed
  let hUM := hrud.sUnion_mem (zfRange_mem hM hfamM)
  let h1M := hrud.singleton_mem hrud.empty_mem
  let hTM := hrud.prod_mem (hrud.singleton_mem hUM) (hrud.prod_mem h1M hrud.omega_mem)
  let hRM := hrud.prod_mem (hrud.singleton_mem hUM)
    (hrud.prod_mem (hrud.singleton_mem h1M) hrud.omega_mem)
  hrud.union_mem (hrud.union_mem hUM hRM) hTM

theorem g4Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) : g4Edges M fam ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrfM : zfRange fam ∈ M := zfRange_mem hM hfamM
  have hUM : (zfRange fam).sUnion ∈ M := hrud.sUnion_mem hrfM
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hrud.empty_mem
  have hPM : (g4Verts fam).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (g4Verts_mem hM hfamM)
  let dtT {k : ℕ} (tn : (Fin k → M) → ZFSet.{u}) (hn : IsDT M k tn) :
      IsDT M k (fun xs ↦ ZFSet.pair (zfRange fam).sUnion (ZFSet.pair ∅ (tn xs))) :=
    (dtConst hUM).pair hM ((dtConst hrud.empty_mem).pair hM hn)
  let dtR {k : ℕ} (tn : (Fin k → M) → ZFSet.{u}) (hn : IsDT M k tn) :
      IsDT M k (fun xs ↦ ZFSet.pair (zfRange fam).sUnion (ZFSet.pair {∅} (tn xs))) :=
    (dtConst hUM).pair hM ((dtConst h1M).pair hM hn)
  rw [g4Edges_def]
  exact sep_mem_isDef_ig hM hPM <|
    ((dtConst hrud.omega_mem).bex htr <| (dtVar 1).eq
      ((dtT _ (dtVar 0)).upair hM (dtT _ ((dtVar 0).succ hM)))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 3).eq ((dtT _ (dtVar 2)).upair hM (dtVar 0))).or <|
    ((dtConst hrud.omega_mem).bex htr <| (dtConst hrfM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hfamM)).and <|
      (dtVar 0).bex htr <| (dtVar 3).eq ((dtR _ (dtVar 2)).upair hM (dtVar 0)))

theorem g4_mem_edges_t_step (hM : M.IsZFModel) (hfamM : fam ∈ M) (hi : i ∈ ZFSet.omega) :
    ({g4TPoint fam i, g4TPoint fam (insert i i)} : ZFSet.{u}) ∈ g4Edges M fam := by
  obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hi
  have hi' : insert (natZF_ig.{u} k) (natZF_ig k) ∈ ZFSet.omega :=
    insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)
  have huV : g4TPoint fam (natZF_ig k) ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hi, rfl⟩)))
  have hvV : g4TPoint fam (insert (natZF_ig k) (natZF_ig k)) ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hi', rfl⟩)))
  exact mem_g4Edges.mpr
    ⟨g4_upair_mem_powerset hM (g4Verts_mem hM hfamM) huV hvV, Or.inl ⟨_, hi, rfl⟩⟩

theorem g4_mem_edges_t_A (hM : M.IsZFModel) (hfamM : fam ∈ M) {A : ZFSet.{u}}
    (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam) (hx : x ∈ A) :
    ({g4TPoint fam i, x} : ZFSet.{u}) ∈ g4Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have huV : g4TPoint fam i ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨i, hi, rfl⟩)))
  have hvV : x ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  exact mem_g4Edges.mpr ⟨g4_upair_mem_powerset hM (g4Verts_mem hM hfamM) huV hvV,
    Or.inr (.inl ⟨i, hi, A, hAR, hiA, x, hx, rfl⟩)⟩

theorem g4_mem_edges_r_A (hM : M.IsZFModel) (hfamM : fam ∈ M) {A : ZFSet.{u}}
    (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam) (hx : x ∈ A) :
    ({g4RPoint fam i, x} : ZFSet.{u}) ∈ g4Edges M fam := by
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨i, hiA⟩
  have huV : g4RPoint fam i ∈ g4Verts fam :=
    mem_g4Verts.mpr (.inr (.inl (mem_g4RVerts.mpr ⟨i, hi, rfl⟩)))
  have hvV : x ∈ g4Verts fam := mem_g4Verts.mpr (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩))
  exact mem_g4Edges.mpr ⟨g4_upair_mem_powerset hM (g4Verts_mem hM hfamM) huV hvV,
    Or.inr (.inr ⟨i, hi, A, hAR, hiA, x, hx, rfl⟩)⟩

theorem g4_R_nbr_mem_A (hfam : ZFSet.IsFunc ZFSet.omega U fam) {A : ZFSet.{u}}
    (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam)
    (he : e ∈ g4Edges M fam) (hre : g4RPoint fam i ∈ e) :
    ∃ x ∈ A, e = {g4RPoint fam i, x} := by
  rcases (mem_g4Edges.mp he).2 with
      ⟨n, _, hp⟩ | ⟨n, _, A', hA'R, _, x, hx, hp⟩ | ⟨n, _, A', hA'R, hnA', x, hx, hp⟩
  · rw [hp] at hre
    rcases ZFSet.mem_insert_iff.mp hre with h | h
    · exact (g4TPoint_ne_g4RPoint fam n i h.symm).elim
    · exact (g4TPoint_ne_g4RPoint fam (insert n n) i (ZFSet.mem_singleton.mp h).symm).elim
  · rw [hp] at hre
    rcases ZFSet.mem_insert_iff.mp hre with h | h
    · exact (g4TPoint_ne_g4RPoint fam n i h.symm).elim
    · exact (g4RPoint_notMem_sUnion fam i
        ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim
  · rw [hp] at hre
    rcases ZFSet.mem_insert_iff.mp hre with h | h
    · obtain rfl : i = n := g4RPoint_inj.mp h
      obtain rfl : A' = A := (hfam.2 i hi).unique hnA' hiA
      exact ⟨x, hx, hp⟩
    · exact (g4RPoint_notMem_sUnion fam i
        ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim

theorem g4_A_nbr_cases
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅)
    {A : ZFSet.{u}} (hi : i ∈ ZFSet.omega) (hiA : ZFSet.pair i A ∈ fam) (hx : x ∈ A)
    (he : e ∈ g4Edges M fam) (hxe : x ∈ e) :
    e = {g4TPoint fam i, x} ∨ e = {g4RPoint fam i, x} := by
  have hxU : x ∈ (zfRange fam).sUnion := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hx⟩
  rcases (mem_g4Edges.mp he).2 with
      ⟨n, _, hp⟩ | ⟨n, hn, A', _, hnA', x', hx', hp⟩ | ⟨n, hn, A', _, hnA', x', hx', hp⟩
  · rw [hp] at hxe
    rcases ZFSet.mem_insert_iff.mp hxe with h | h
    · exact (g4TPoint_notMem_sUnion fam n (h ▸ hxU)).elim
    · exact (g4TPoint_notMem_sUnion fam (insert n n)
        ((ZFSet.mem_singleton.mp h) ▸ hxU)).elim
  · rw [hp] at hxe
    rcases ZFSet.mem_insert_iff.mp hxe with h | h
    · exact (g4TPoint_notMem_sUnion fam n (h ▸ hxU)).elim
    · obtain rfl : x = x' := ZFSet.mem_singleton.mp h
      obtain rfl := unique_index_of_disjoint hdisj hi hn hiA hnA' hx hx'
      exact Or.inl hp
  · rw [hp] at hxe
    rcases ZFSet.mem_insert_iff.mp hxe with h | h
    · exact (g4RPoint_notMem_sUnion fam n (h ▸ hxU)).elim
    · obtain rfl : x = x' := ZFSet.mem_singleton.mp h
      obtain rfl := unique_index_of_disjoint hdisj hi hn hiA hnA' hx hx'
      exact Or.inr hp

/-- Properties of $G_4$ for a disjoint family `fam` of nonempty finite sets indexed by `ω`. -/
theorem g4_props (hM : M.IsZFModel) (hfamM : fam ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → A ≠ ∅)
    (hfin : ∀ n ∈ ZFSet.omega, ∀ A, ZFSet.pair n A ∈ fam → Finite ↥A)
    (hdisj : ∀ n ∈ ZFSet.omega, ∀ m ∈ ZFSet.omega, n ≠ m → ∀ A B,
      ZFSet.pair n A ∈ fam → ZFSet.pair m B ∈ fam → A ∩ B = ∅) :
    g4Verts fam ∈ M ∧ g4Edges M fam ∈ M ∧ IsZFGraph (g4Verts fam) (g4Edges M fam) ∧
      IsZFInfinite (g4Verts fam) ∧ IsZFLocallyFinite (g4Verts fam) (g4Edges M fam) ∧
      IsZFConnected (g4Verts fam) (g4Edges M fam) := by
  have hG : IsZFGraph (g4Verts fam) (g4Edges M fam) := isZFGraph_iff.mpr fun e he ↦ by
    rcases (mem_g4Edges.mp he).2 with
        ⟨n, hn, rfl⟩ | ⟨n, hn, A, hAR, _, x, hx, rfl⟩ | ⟨n, hn, A, hAR, _, x, hx, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hn
      have hn' : insert (natZF_ig.{u} k) (natZF_ig k) ∈ ZFSet.omega :=
        insert_natZF_ig k ▸ natZF_ig_mem_omega (k + 1)
      exact ⟨g4TPoint fam (natZF_ig k),
        mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hn, rfl⟩))),
        g4TPoint fam (insert (natZF_ig k) (natZF_ig k)),
        mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hn', rfl⟩))),
        fun h ↦ ne_insert_self_zf _ (g4TPoint_inj.mp h), rfl⟩
    · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
      exact ⟨g4TPoint fam n, mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hn, rfl⟩))),
        x, mem_g4Verts.mpr (.inl hxU), fun h ↦ g4TPoint_notMem_sUnion fam n (h ▸ hxU), rfl⟩
    · have hxU := ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩
      exact ⟨g4RPoint fam n, mem_g4Verts.mpr (.inr (.inl (mem_g4RVerts.mpr ⟨_, hn, rfl⟩))),
        x, mem_g4Verts.mpr (.inl hxU), fun h ↦ g4RPoint_notMem_sUnion fam n (h ▸ hxU), rfl⟩
  have hinf : IsZFInfinite (g4Verts fam) := by
    rw [isZFInfinite_iff]
    refine Infinite.of_injective
      (fun k : ℕ ↦ (⟨g4TPoint fam (natZF_ig k),
        mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))⟩ :
          ↥(g4Verts fam)))
      fun m n h ↦ natZF_ig_injective (g4TPoint_inj.mp (congrArg Subtype.val h))
  have hlf : IsZFLocallyFinite (g4Verts fam) (g4Edges M fam) := by
    rw [isZFLocallyFinite_iff]; intro v
    rcases mem_g4Verts.mp v.2 with hvA | hvR | hvT
    · obtain ⟨A, hAR, hvA'⟩ := ZFSet.mem_sUnion.mp hvA
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      refine finite_neighborSet_of_bound (finite_insert_set (g4TPoint fam n)
          (finite_singleton_set (g4RPoint fam n))) fun w hadj ↦ ?_
      have hw_in : w.1 ∈ ({v.1, w.1} : ZFSet.{u}) :=
        ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
      rcases g4_A_nbr_cases hdisj hnω hnA hvA' (zfSimpleGraph_adj.mp hadj).2
          (ZFSet.mem_insert _ _) with hp | hp <;> rw [hp] at hw_in
      · rcases ZFSet.mem_insert_iff.mp hw_in with h | h
        · exact h ▸ ZFSet.mem_insert _ _
        · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (ZFSet.mem_singleton.mp h).symm)).elim
      · rcases ZFSet.mem_insert_iff.mp hw_in with h | h
        · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr h)
        · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (ZFSet.mem_singleton.mp h).symm)).elim
    · obtain ⟨n, hnω, hvr⟩ := mem_g4RVerts.mp hvR
      obtain ⟨A, hnA, _⟩ := hfam.2 n hnω
      refine finite_neighborSet_of_bound (hfin n hnω A hnA) fun w hadj ↦ ?_
      obtain ⟨x, hxA, hp⟩ := g4_R_nbr_mem_A hfam hnω hnA (zfSimpleGraph_adj.mp hadj).2
        (hvr ▸ ZFSet.mem_insert _ _)
      have hw_in : w.1 ∈ ({g4RPoint fam n, x} : ZFSet.{u}) :=
        hp ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
      rcases ZFSet.mem_insert_iff.mp hw_in with h | h
      · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvr.trans h.symm))).elim
      · exact (ZFSet.mem_singleton.mp h) ▸ hxA
    · obtain ⟨n, hnω, hvt⟩ := mem_g4TVerts.mp hvT
      obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
      obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) hnω
      refine finite_neighborSet_of_bound (finite_insert_set (g4TPoint fam (natZF_ig (k + 1)))
          (finite_insert_set (g4TPoint fam (natZF_ig (k - 1))) (hfin _ hnω A hkA)))
        fun w hadj ↦ ?_
      have hv_in : v.1 ∈ ({v.1, w.1} : ZFSet.{u}) := ZFSet.mem_insert _ _
      have hw_in : w.1 ∈ ({v.1, w.1} : ZFSet.{u}) :=
        ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
      rcases (mem_g4Edges.mp (zfSimpleGraph_adj.mp hadj).2).2 with
          ⟨j, hj, hp⟩ | ⟨j, _, A', hA'R, hjA', x, hx, hp⟩ | ⟨j, _, A', hA'R, _, x, hx, hp⟩
      · obtain ⟨r, rfl⟩ := mem_omega_iff_natZF_ig.mp hj
        rw [hp] at hv_in hw_in; rw [hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · obtain rfl := natZF_ig_injective (g4TPoint_inj.mp h)
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans h'.symm))).elim
          · rw [ZFSet.mem_singleton.mp h', insert_natZF_ig k]; exact ZFSet.mem_insert _ _
        · have hr1 : natZF_ig k = natZF_ig (r + 1) :=
            g4TPoint_inj.mp ((ZFSet.mem_singleton.mp h).trans (congrArg (g4TPoint fam)
              (insert_natZF_ig r)))
          have hkEq : r = k - 1 := by have := natZF_ig_injective hr1; omega
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · rw [h', hkEq]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _)
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans
              ((congrArg (g4TPoint fam) (hr1.trans (insert_natZF_ig r).symm)).trans
                (ZFSet.mem_singleton.mp h').symm)))).elim
      · rw [hp] at hv_in hw_in; rw [hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · obtain rfl := g4TPoint_inj.mp h
          rcases ZFSet.mem_insert_iff.mp hw_in with h' | h'
          · exact ((zfSimpleGraph_adj.mp hadj).1 (Subtype.ext (hvt.trans h'.symm))).elim
          · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _
              ((ZFSet.mem_singleton.mp h').symm ▸ ((hfam.2 _ hnω).unique hjA' hkA) ▸ hx))
        · exact (g4TPoint_notMem_sUnion fam (natZF_ig k)
            ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim
      · rw [hp, hvt] at hv_in
        rcases ZFSet.mem_insert_iff.mp hv_in with h | h
        · exact (g4TPoint_ne_g4RPoint fam (natZF_ig k) j h).elim
        · exact (g4TPoint_notMem_sUnion fam (natZF_ig k)
            ((ZFSet.mem_singleton.mp h) ▸ ZFSet.mem_sUnion.mpr ⟨A', hA'R, hx⟩)).elim
  have hconn : IsZFConnected (g4Verts fam) (g4Edges M fam) := by
    let t0 : ↥(g4Verts fam) := ⟨g4TPoint fam (natZF_ig 0),
      mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, natZF_ig_mem_omega 0, rfl⟩)))⟩
    have hreach_t : ∀ k : ℕ, (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Reachable
        ⟨g4TPoint fam (natZF_ig k), mem_g4Verts.mpr (.inr (.inr
          (mem_g4TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))⟩ t0 := by
      intro k; induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hkV : g4TPoint fam (natZF_ig k) ∈ g4Verts fam :=
          mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, natZF_ig_mem_omega k, rfl⟩)))
        have hk1V : g4TPoint fam (natZF_ig (k + 1)) ∈ g4Verts fam :=
          mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, natZF_ig_mem_omega (k + 1), rfl⟩)))
        have hadj : (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Adj
            ⟨g4TPoint fam (natZF_ig (k + 1)), hk1V⟩
            ⟨g4TPoint fam (natZF_ig k), hkV⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have := natZF_ig_injective (g4TPoint_inj.mp (congrArg Subtype.val h)); omega,
            by dsimp only; rw [upair_comm_ig, ← insert_natZF_ig k]
               exact g4_mem_edges_t_step hM hfamM (natZF_ig_mem_omega k)⟩
        exact hadj.reachable.trans ih
    have hreach : ∀ v : ↥(g4Verts fam),
        (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Reachable v t0 := fun v ↦ by
      rcases mem_g4Verts.mp v.2 with hvA | hvR | hvT
      · obtain ⟨A, hAR, hvA'⟩ := ZFSet.mem_sUnion.mp hvA
        obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
        have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        have hadj : (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Adj v
            ⟨g4TPoint fam (natZF_ig k),
              mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hvt : v.1 = g4TPoint fam (natZF_ig k) := congrArg Subtype.val h
            exact g4TPoint_notMem_sUnion fam (natZF_ig k) (hvt ▸ hvA),
            upair_comm_ig _ _ ▸ g4_mem_edges_t_A hM hfamM hnω hnA hvA'⟩
        exact hadj.reachable.trans (hreach_t k)
      · obtain ⟨n, hnω, hvr⟩ := mem_g4RVerts.mp hvR
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        obtain ⟨A, hkA, _⟩ := hfam.2 (natZF_ig k) hnω
        obtain ⟨x, hxA⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left (hne _ hnω A hkA)
        have hxU := ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hkA⟩, hxA⟩
        have hadj1 : (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Adj v
            ⟨x, mem_g4Verts.mpr (.inl hxU)⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ g4RPoint_notMem_sUnion fam (natZF_ig k)
            ((congrArg Subtype.val h ▸ hvr) ▸ hxU),
            hvr ▸ g4_mem_edges_r_A hM hfamM hnω hkA hxA⟩
        have hadj2 : (zfSimpleGraph (g4Verts fam) (g4Edges M fam)).Adj
            ⟨x, mem_g4Verts.mpr (.inl hxU)⟩
            ⟨g4TPoint fam (natZF_ig k),
              mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ :=
          zfSimpleGraph_adj.mpr ⟨fun h ↦ by
            have hxt : x = g4TPoint fam (natZF_ig k) := congrArg Subtype.val h
            exact g4TPoint_notMem_sUnion fam (natZF_ig k) (hxt ▸ hxU),
            upair_comm_ig _ _ ▸ g4_mem_edges_t_A hM hfamM hnω hkA hxA⟩
        exact hadj1.reachable.trans (hadj2.reachable.trans (hreach_t k))
      · obtain ⟨n, hnω, hvt⟩ := mem_g4TVerts.mp hvT
        obtain ⟨k, rfl⟩ := mem_omega_iff_natZF_ig.mp hnω
        rw [show v = ⟨g4TPoint fam (natZF_ig k),
          mem_g4Verts.mpr (.inr (.inr (mem_g4TVerts.mpr ⟨_, hnω, rfl⟩)))⟩ from Subtype.ext hvt]
        exact hreach_t k
    rw [isZFConnected_iff, SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm, ⟨t0⟩⟩
  exact ⟨g4Verts_mem hM hfamM, g4Edges_mem hM hfamM, hG, hinf, hlf, hconn⟩

attribute [nolint defsWithUnderscore]
  g2Root g2Verts g2Edges g21Verts g21Edges g3Point g3TVerts g3Verts g3Edges
  g4TPoint g4RPoint g4TVerts g4RVerts g4Verts g4Edges

end Papers.arxiv_2309_06116
