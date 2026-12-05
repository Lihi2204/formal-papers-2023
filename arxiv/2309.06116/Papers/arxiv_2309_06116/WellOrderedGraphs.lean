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

/-!
# Section 3: Colorings and Covering Properties on Well-Ordered Graphs in ZF

Coloring, distinguishing, and covering theorems for graphs on well-orderable vertex sets inside an
arbitrary transitive $\mathsf{ZF}$ model without the Axiom of Choice, together with the
Delhommé–Morillon non-disjointness lemma and the $K_2$ distinguishing-index counterexample and
sharp characterization, from Section 3 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh,
*"Distinguishing colorings, proper colorings, and covering properties without the Axiom of Choice"*
(`arXiv:2309.06116`), proved under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

open scoped Ordinal

variable {M : ZFClass.{u}} {V E C D X Y A f : ZFSet.{u}}

/-! ### 0. Internal Definability, Transfinite Recursion, and Well-Orderability Helpers -/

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

private lemma singleton_notMem_edges (hG : IsZFGraph V E) (x : ZFSet.{u}) :
    ({x, x} : ZFSet.{u}) ∉ E := fun hx ↦ by
  obtain ⟨u, _, v, _, hne, heq⟩ := isZFGraph_iff.mp hG {x, x} hx
  rcases upair_eq_iff_local.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

private lemma mem_zfId_iff_local {A p : ZFSet.{u}} :
    p ∈ ZFClass.zfId A ↔ ∃ u ∈ A, p = ZFSet.pair u u :=
  ZFSet.mem_sep.trans ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨u, hu, hp⟩ ↦ ⟨hp ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hu⟩, u, hu, hp⟩⟩

private lemma mem_sym2_iff_mem_upair {x a b : ↥V} :
    x ∈ s(a, b) ↔ x.1 ∈ ({a.1, b.1} : ZFSet.{u}) := by
  simp only [Sym2.mem_iff, ZFSet.mem_insert_iff, ZFSet.mem_singleton, Subtype.ext_iff]

private lemma sym2_eq_iff_upair_eq {a₁ b₁ a₂ b₂ : ↥V} :
    s(a₁, b₁) = s(a₂, b₂) ↔ ({a₁.1, b₁.1} : ZFSet.{u}) = {a₂.1, b₂.1} := by
  simp only [Sym2.eq_iff, upair_eq_iff_local, Subtype.ext_iff]

private lemma mem_verts_of_mem_edge (hG : IsZFGraph V E) {e v : ZFSet.{u}}
    (he : e ∈ E) (hv : v ∈ e) : v ∈ V := by
  obtain ⟨a, ha, b, hb, _, rfl⟩ := isZFGraph_iff.mp hG e he
  exact (ZFSet.mem_insert_iff.mp hv).elim (· ▸ ha) (fun h ↦ ZFSet.mem_singleton.mp h ▸ hb)

private lemma exists_mem_toEdgeSym2Set_of_mem_edge (hG : IsZFGraph V E) {F : ZFSet.{u}}
    (hFE : F ⊆ E) {e : ZFSet.{u}} {v : ↥V} (he : e ∈ F) (hv : v.1 ∈ e) :
    ∃ s ∈ toEdgeSym2Set V F, v ∈ s := by
  obtain ⟨a, ha, b, hb, hne, rfl⟩ := isZFGraph_iff.mp hG e (hFE he)
  exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
    mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩,
    mem_sym2_iff_mem_upair.mpr hv⟩

private theorem exists_ord_subset_rec (hM : M.IsZFModel) {B : ZFSet.{u}} (hBM : B ∈ M)
    {ξ : Ordinal.{u}} (hξM : ξ.toZFSet ∈ M)
    {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hdefP : ZFClass.IsDef M 3 fun xs ↦ P (xs 1).1 (xs 2).1 (xs 0).1) :
    ∃ (S gOf : Ordinal.{u} → ZFSet.{u}) (F : ZFSet.{u}), F ∈ M ∧
      (∀ α : Ordinal.{u}, S α = B.sep (P α.toZFSet (gOf α))) ∧
      (∀ α : Ordinal.{u}, ∀ w ∈ α.toZFSet, ∀ y,
        ZFSet.pair w y ∈ gOf α ↔ ∃ β < α, w = β.toZFSet ∧ y = S β) ∧
      (∀ α < ξ, S α ∈ M ∧ S α ⊆ B) ∧
      (∀ p, p ∈ F ↔ ∃ α < ξ, p = ZFSet.pair α.toZFSet (S α)) := by
  let hrud := hM.isRudimentaryClosed
  let P' : (Fin 2 → M) → ZFSet.{u} → Prop := fun ps z ↦ P (ps 0).1 (ps 1).1 z
  have hdefP' : ZFClass.IsDef M 3 fun xs ↦ P' (xs ∘ Fin.succ) (xs 0).1 := hdefP.congr fun _ ↦ .rfl
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ B.sep (P u g)
  have hstep_mem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦
    hM.sep_mem_param hBM hdefP' ![⟨u, hu⟩, ⟨g, hg⟩]
  have hstep_def : ZFClass.IsDef M 3 fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1 :=
    ((hM.isDef_eq_sep hBM hdefP').relabel ![2, 0, 1]).congr fun _ ↦ Iff.rfl
  obtain ⟨hrecM, hrecDef⟩ := hM.wfRecStep_mem_and_def hstep_mem hstep_def
  let S : Ordinal.{u} → ZFSet.{u} := fun α ↦ ZFClass.wfRecStep step α.toZFSet
  let gOf : Ordinal.{u} → ZFSet.{u} := fun α ↦
    ZFSet.iUnion fun w : α.toZFSet.transitiveClosure ↦ {ZFSet.pair w.1 (ZFClass.wfRecStep step w.1)}
  have hS_eq : ∀ α : Ordinal.{u}, S α = B.sep (P α.toZFSet (gOf α)) :=
    fun α ↦ ZFClass.wfRecStep_eq step α.toZFSet
  have hdGraph : ZFClass.IsDef M 2
      (fun xs ↦ (xs 1).1 = ZFSet.pair (xs 0).1 (ZFClass.wfRecStep step (xs 0).1)) :=
    (ZFClass.IsDef.ex ((hrecDef.relabel ![1, 0]).and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))).congr fun xs ↦
      ⟨fun h ↦ ⟨⟨_, hrecM _ (xs 0).2⟩, rfl, h⟩, fun ⟨_, hv, hp⟩ ↦ hv ▸ hp⟩
  obtain ⟨F, hFM, hF⟩ := hdGraph.replacement
    (P := fun u p ↦ p.1 = ZFSet.pair u.1 (ZFClass.wfRecStep step u.1)) hM.satisfiesReplacement hξM
    (fun u _ ↦ ⟨⟨_, hrud.pair_mem u.2 (hrecM _ u.2)⟩, rfl, fun _ h ↦ Subtype.ext h⟩)
  refine ⟨S, gOf, F, hFM, hS_eq, fun α w hw y ↦ ?_,
    fun α hαξ ↦ ⟨hrecM _ (hM.toZFSet_mem_of_le hξM hαξ.le), hS_eq α ▸ ZFSet.sep_subset⟩,
    fun p ↦ ?_⟩
  · obtain ⟨β, hβα, hwEq⟩ := Ordinal.mem_toZFSet_iff.mp hw
    simp only [gOf, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    refine ⟨fun ⟨u, hp⟩ ↦ ?_, fun ⟨γ, _, hγw, hy⟩ ↦ hy ▸ ⟨⟨γ.toZFSet,
      ZFSet.subset_transitiveClosure _ (hγw ▸ hw)⟩,
      congrArg (fun a ↦ ZFSet.pair a (ZFClass.wfRecStep step γ.toZFSet)) hγw⟩⟩
    obtain ⟨hu, rfl⟩ := ZFSet.pair_injective hp
    exact ⟨β, hβα, hwEq.symm, congrArg (ZFClass.wfRecStep step) (hu.symm.trans hwEq.symm)⟩
  · refine (hF p).trans ⟨fun ⟨_, u, hu, hp⟩ ↦ ?_, fun ⟨α, hαξ, hp⟩ ↦ ?_⟩
    · obtain ⟨α, hαξ, hαu⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact ⟨α, hαξ, hp.trans (by rw [← hαu])⟩
    · have huM := hM.toZFSet_mem_of_le hξM hαξ.le
      exact ⟨hp ▸ hrud.pair_mem huM (hrecM _ huM), ⟨α.toZFSet, huM⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hαξ, hp⟩

private lemma cardLE_of_subset (hM : M.IsZFModel) (hXM : X ∈ M) (hYM : Y ∈ M) (hXY : X ⊆ Y) :
    CardLE M X Y := by
  let htr := hM.isTransitiveClass
  let f := (X.prod Y).sep fun p ↦ ∃ x, x ∈ X ∧ p = ZFSet.pair x x
  have hfM : f ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨X, hXM⟩).and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![0, 0, 1]))).congr fun _ ↦
      ⟨fun ⟨x, hx, hp⟩ ↦ ⟨⟨x, htr.mem_of_mem hXM hx⟩, hx, hp⟩,
       fun ⟨x, hx, hp⟩ ↦ ⟨x.1, hx, hp⟩⟩).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hXM hYM)
  refine cardLE_iff.mpr ⟨f, hfM, ⟨ZFSet.sep_subset, fun x hx ↦
    ⟨x, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hXY hx⟩, x, hx, rfl⟩, fun y hy ↦ ?_⟩⟩,
    fun x₁ _ x₂ _ b h₁ h₂ ↦ ?_⟩
  · obtain ⟨_, _, hEq⟩ := (ZFSet.mem_sep.mp hy).2
    exact (ZFSet.pair_injective hEq).2.trans (ZFSet.pair_injective hEq).1.symm
  · obtain ⟨_, _, hEq1⟩ := (ZFSet.mem_sep.mp h₁).2; obtain ⟨_, _, hEq2⟩ := (ZFSet.mem_sep.mp h₂).2
    exact (ZFSet.pair_injective hEq1).1.trans ((ZFSet.pair_injective hEq1).2.symm.trans
      ((ZFSet.pair_injective hEq2).2.trans (ZFSet.pair_injective hEq2).1.symm))

/-- Well-orderability in `M` transfers downward along `CardLE M X Y`. -/
theorem isZFWellOrderable_of_cardLE (hM : M.IsZFModel) (hXM : X ∈ M) (hYM : Y ∈ M)
    (hle : CardLE M X Y) (hwo : IsZFWellOrderable M Y) : IsZFWellOrderable M X := by
  obtain ⟨j, hjM, hj⟩ := cardLE_iff.mp hle
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq
  let winv := ZFClass.zfInv Y ξ.toZFSet w
  have hwinvM : winv ∈ M := hM.zfInv_mem hξM hYM hwM
  have hwinv := ZFClass.zfInv_isZFBijection hw
  let g := ZFClass.zfComp X ξ.toZFSet j winv
  have hgM : g ∈ M := hM.zfComp_mem hXM hYM hξM hjM hwinvM hj.1.1
  have hg : ZFSet.IsZFInjection X ξ.toZFSet g := ZFClass.zfComp_isZFInjection hj hwinv.isZFInjection
  let htr := hM.isTransitiveClass
  let R := (X.prod X).sep fun p ↦ ∃ a b α β,
    p = ZFSet.pair a b ∧ ZFSet.pair a α ∈ g ∧ ZFSet.pair b β ∈ g ∧ α ∈ β
  have hRM : R ∈ M := ((ZFClass.IsDef.ex (ZFClass.IsDef.ex (ZFClass.IsDef.ex (ZFClass.IsDef.ex
      (((ZFClass.zfDef_isPair.toIsDef hM).relabel ![3, 2, 4]).and
        ((ZFClass.isDef_pairMem_const hM ⟨g, hgM⟩ 3 1).and
          ((ZFClass.isDef_pairMem_const hM ⟨g, hgM⟩ 2 0).and
            (ZFClass.IsDef.of_mem 1 0)))))))).congr fun _ ↦
      ⟨fun ⟨a, b, α, β, hp, ha, hb, hlt⟩ ↦
        let h1 := ZFSet.pair_mem_prod.mp (hg.1.1 ha)
        let h2 := ZFSet.pair_mem_prod.mp (hg.1.1 hb)
        ⟨⟨a, htr.mem_of_mem hXM h1.1⟩, ⟨b, htr.mem_of_mem hXM h2.1⟩,
          ⟨α, htr.mem_of_mem hξM h1.2⟩, ⟨β, htr.mem_of_mem hξM h2.2⟩, hp, ha, hb, hlt⟩,
       fun ⟨a, b, α, β, hp, ha, hb, hlt⟩ ↦ ⟨a.1, b.1, α.1, β.1, hp, ha, hb, hlt⟩⟩).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hXM hXM)
  let gm : ↥X → ↥(ξ.toZFSet) := zfFuncToMap hg.1
  have hgminj : Function.Injective gm := fun x₁ x₂ h ↦ Subtype.ext
    (hg.2 x₁.1 x₁.2 x₂.1 x₂.2 (gm x₁).1 (pair_zfFuncToMap_mem hg.1 x₁)
      (by rw [h]; exact pair_zfFuncToMap_mem hg.1 x₂))
  have hRiff : (fun a b : ↥X ↦ ZFSet.pair a.1 b.1 ∈ R) =
      Function.onFun (Subrel (· ∈ ·) (· ∈ ξ.toZFSet)) gm := by
    ext a b; simp only [R, ZFSet.mem_sep, Subrel, Function.onFun]
    refine ⟨fun ⟨_, _, _, α, β, hp, haα, hbβ, hαβ⟩ ↦ ?_, fun h ↦
      ⟨ZFSet.pair_mem_prod.mpr ⟨a.2, b.2⟩, a.1, b.1, (gm a).1, (gm b).1, rfl,
        pair_zfFuncToMap_mem hg.1 a, pair_zfFuncToMap_mem hg.1 b, h⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    have hα := (hg.1.2 a.1 a.2).unique (pair_zfFuncToMap_mem hg.1 a) haα
    have hβ := (hg.1.2 b.1 b.2).unique (pair_zfFuncToMap_mem hg.1 b) hbβ
    change (gm a).1 ∈ (gm b).1; rw [hα, hβ]; exact hαβ
  have : IsWellOrder ↥(ξ.toZFSet) (Subrel (· ∈ ·) (· ∈ ξ.toZFSet)) :=
    (ZFSet.isOrdinal_toZFSet ξ).isWellOrder
  exact (isZFWellOrderable_iff_exists_wellOrder hM hXM).mpr ⟨R, hRM, hRiff ▸ hgminj.isWellOrder _⟩

private lemma isWellOrder_prod_lex_ord :
    IsWellOrder (Ordinal.{u} × Ordinal.{u})
      (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := by
  rw [WellFounded.isWellOrder_iff_exists_not_lt_and_eq_or_gt]
  intro s ⟨p₀, hp₀⟩
  let a₀ := sInf (Prod.fst '' s)
  obtain ⟨⟨_, b₁⟩, hb₁s, rfl⟩ : a₀ ∈ Prod.fst '' s := csInf_mem ⟨p₀.1, p₀, hp₀, rfl⟩
  let b₀ := sInf {b | (a₀, b) ∈ s}
  have hb₀s : (a₀, b₀) ∈ s := csInf_mem (s := {b | (a₀, b) ∈ s}) ⟨b₁, hb₁s⟩
  refine ⟨(a₀, b₀), hb₀s, fun ⟨a, b⟩ habs ↦ ?_⟩
  have ha : a₀ ≤ a := csInf_le' (s := Prod.fst '' s) ⟨(a, b), habs, rfl⟩
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact ⟨fun h ↦ h.elim (lt_asymm hlt) (fun ⟨heq, _⟩ ↦ hlt.ne heq.symm),
      Or.inr (Or.inl hlt)⟩
  · have hb : b₀ ≤ b := csInf_le' (s := {b' | (a₀, b') ∈ s}) habs
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact ⟨fun h ↦ h.elim (lt_irrefl _) (fun ⟨_, h'⟩ ↦ lt_irrefl _ h'), Or.inl rfl⟩
    · exact ⟨fun h ↦ h.elim (lt_irrefl _) (fun ⟨_, h'⟩ ↦ lt_asymm hlt h'),
        Or.inr (Or.inr ⟨rfl, hlt⟩)⟩

/-- If the vertex set `V` of a graph `(V, E)` in `M` is well-orderable in `M`, then the edge set
`E` is also well-orderable in `M`. -/
theorem isZFWellOrderable_edges (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : IsZFWellOrderable M E := by
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let hasIdx (e α β : ZFSet.{u}) : Prop :=
    ∃ u v, e = {u, v} ∧ ZFSet.pair α u ∈ w ∧ ZFSet.pair β v ∈ w ∧ α ∈ β
  have hIdxMem : ∀ {e α β}, hasIdx e α β → e ∈ M ∧ α ∈ M ∧ β ∈ M := by
    rintro e α β ⟨u, v, rfl, hwu, hwv, _⟩
    have h1 := ZFSet.pair_mem_prod.mp (hw.1.1 hwu); have h2 := ZFSet.pair_mem_prod.mp (hw.1.1 hwv)
    exact ⟨hrud.upair_mem (htr.mem_of_mem hVM h1.2) (htr.mem_of_mem hVM h2.2),
      htr.mem_of_mem hξM h1.1, htr.mem_of_mem hξM h2.1⟩
  have hdefIdx : ZFClass.IsDef M 3 fun xs ↦ hasIdx (xs 0).1 (xs 1).1 (xs 2).1 :=
    (ZFClass.IsDef.ex (ZFClass.IsDef.ex
      (((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]).and
        ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 3 1).and
          ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 4 0).and
            (ZFClass.IsDef.of_mem 3 4)))))).congr fun _ ↦
      ⟨fun ⟨u, v, he, hwu, hwv, hlt⟩ ↦
        ⟨⟨u, htr.mem_of_mem hVM (ZFSet.pair_mem_prod.mp (hw.1.1 hwu)).2⟩,
          ⟨v, htr.mem_of_mem hVM (ZFSet.pair_mem_prod.mp (hw.1.1 hwv)).2⟩, he, hwu, hwv, hlt⟩,
       fun ⟨u, v, he, hwu, hwv, hlt⟩ ↦ ⟨u.1, v.1, he, hwu, hwv, hlt⟩⟩
  let R := (E.prod E).sep fun p ↦ ∃ e₁ e₂ α₁ β₁ α₂ β₂,
    p = ZFSet.pair e₁ e₂ ∧ hasIdx e₁ α₁ β₁ ∧ hasIdx e₂ α₂ β₂ ∧ (α₁ ∈ α₂ ∨ (α₁ = α₂ ∧ β₁ ∈ β₂))
  have hRM : R ∈ M := ((ZFClass.IsDef.ex (ZFClass.IsDef.ex (ZFClass.IsDef.ex (ZFClass.IsDef.ex
      (ZFClass.IsDef.ex (ZFClass.IsDef.ex
        (((ZFClass.zfDef_isPair.toIsDef hM).relabel ![5, 4, 6]).and
          ((hdefIdx.relabel ![5, 3, 2]).and ((hdefIdx.relabel ![4, 1, 0]).and
            ((ZFClass.IsDef.of_mem 3 1).or
              ((ZFClass.IsDef.of_eq 3 1).and (ZFClass.IsDef.of_mem 2 0)))))))))))).congr fun _ ↦
      ⟨fun ⟨e₁, e₂, α₁, β₁, α₂, β₂, hp, hi₁, hi₂, hlex⟩ ↦
        let hm₁ := hIdxMem hi₁; let hm₂ := hIdxMem hi₂
        ⟨⟨e₁, hm₁.1⟩, ⟨e₂, hm₂.1⟩, ⟨α₁, hm₁.2.1⟩, ⟨β₁, hm₁.2.2⟩,
          ⟨α₂, hm₂.2.1⟩, ⟨β₂, hm₂.2.2⟩, hp, hi₁, hi₂, hlex⟩,
       fun ⟨e₁, e₂, α₁, β₁, α₂, β₂, hp, hi₁, hi₂, hlex⟩ ↦
        ⟨e₁.1, e₂.1, α₁.1, β₁.1, α₂.1, β₂.1, hp, hi₁, hi₂, hlex⟩⟩).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hEM hEM)
  have huniq : ∀ e ∈ E, ∃! pq : Ordinal.{u} × Ordinal.{u},
      hasIdx e pq.1.toZFSet pq.2.toZFSet := fun e he ↦ by
    obtain ⟨u, huV, v, hvV, hne, rfl⟩ := isZFGraph_iff.mp hG e he
    obtain ⟨au, hau, hwu⟩ := hw.2.2 u huV; obtain ⟨av, hav, hwv⟩ := hw.2.2 v hvV
    obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hau
    obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hav
    have hαβne : α ≠ β := fun h ↦ hne ((hw.1.2 _ hau).unique hwu (h ▸ hwv))
    have hcheck : ∀ {γ₁ δ₁ γ₂ δ₂ : Ordinal.{u}}, hasIdx ({u, v} : ZFSet.{u}) γ₁.toZFSet δ₁.toZFSet →
        hasIdx ({u, v} : ZFSet.{u}) γ₂.toZFSet δ₂.toZFSet → (γ₁, δ₁) = (γ₂, δ₂) := by
      rintro γ₁ δ₁ γ₂ δ₂ ⟨u₁, v₁, he₁, hw₁, hw₁', hlt₁⟩ ⟨u₂, v₂, he₂, hw₂, hw₂', hlt₂⟩
      have hm₁ := (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁)).1
      have hm₁' := (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁')).1
      have hm₂ := (ZFSet.pair_mem_prod.mp (hw.1.1 hw₂)).1
      have hm₂' := (ZFSet.pair_mem_prod.mp (hw.1.1 hw₂')).1
      rcases upair_eq_iff_local.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Prod.ext (Ordinal.toZFSet_injective (hw.2.1 _ hm₁ _ hm₂ _ hw₁ hw₂))
          (Ordinal.toZFSet_injective (hw.2.1 _ hm₁' _ hm₂' _ hw₁' hw₂'))
      · have h1 := Ordinal.toZFSet_injective (hw.2.1 _ hm₁ _ hm₂' _ hw₁ hw₂')
        have h2 := Ordinal.toZFSet_injective (hw.2.1 _ hm₁' _ hm₂ _ hw₁' hw₂)
        exact (lt_asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt₁)
          (h1 ▸ h2 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mp hlt₂)).elim
    rcases lt_or_gt_of_ne hαβne with hlt | hgt
    · exact ⟨(α, β), ⟨u, v, rfl, hwu, hwv, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩,
        fun ⟨γ, δ⟩ hh ↦ hcheck hh ⟨u, v, rfl, hwu, hwv, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩⟩
    · have hi : hasIdx ({u, v} : ZFSet.{u}) β.toZFSet α.toZFSet :=
        ⟨v, u, upair_comm_local u v, hwv, hwu, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt⟩
      exact ⟨(β, α), hi, fun ⟨γ, δ⟩ hh ↦ hcheck hh hi⟩
  let code : ↥E → Ordinal.{u} × Ordinal.{u} := fun e ↦ Classical.choose (huniq e.1 e.2)
  have hcode_inj : Function.Injective code := fun e₁ e₂ h ↦ by
    obtain ⟨⟨u₁, v₁, he₁, hw₁, hw₁', _⟩, _⟩ := Classical.choose_spec (huniq e₁.1 e₁.2)
    obtain ⟨⟨u₂, v₂, he₂, hw₂, hw₂', _⟩, _⟩ := Classical.choose_spec (huniq e₂.1 e₂.2)
    have huEq := (hw.1.2 _ (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁)).1).unique hw₁
      (congrArg Prod.fst h ▸ hw₂)
    have hvEq := (hw.1.2 _ (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁')).1).unique hw₁'
      (congrArg Prod.snd h ▸ hw₂')
    exact Subtype.ext (he₁.trans (by rw [huEq, hvEq]; exact he₂.symm))
  have hRiff : (fun e₁ e₂ : ↥E ↦ ZFSet.pair e₁.1 e₂.1 ∈ R) =
      Function.onFun (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) code := by
    ext e₁ e₂; simp only [R, ZFSet.mem_sep, Function.onFun]
    obtain ⟨hi₁, hun₁⟩ := Classical.choose_spec (huniq e₁.1 e₁.2)
    obtain ⟨hi₂, hun₂⟩ := Classical.choose_spec (huniq e₂.1 e₂.2)
    refine ⟨fun ⟨_, _, _, a₁, b₁, a₂, b₂, hp, h₁, h₂, hlex⟩ ↦ ?_, fun hlex ↦
      ⟨ZFSet.pair_mem_prod.mpr ⟨e₁.2, e₂.2⟩, e₁.1, e₂.1, (code e₁).1.toZFSet, (code e₁).2.toZFSet,
        (code e₂).1.toZFSet, (code e₂).2.toZFSet, rfl, hi₁, hi₂,
        hlex.imp Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (fun ⟨heq, h⟩ ↦ ⟨congrArg Ordinal.toZFSet heq, Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩)⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    rcases h₁ with ⟨u₁, v₁, he₁, hw₁, hw₁', hlt₁⟩; rcases h₂ with ⟨u₂, v₂, he₂, hw₂, hw₂', hlt₂⟩
    obtain ⟨γ₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁)).1
    obtain ⟨δ₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hw.1.1 hw₁')).1
    obtain ⟨γ₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hw.1.1 hw₂)).1
    obtain ⟨δ₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hw.1.1 hw₂')).1
    have heq₁ := hun₁ (γ₁, δ₁) ⟨u₁, v₁, he₁, hw₁, hw₁', hlt₁⟩
    have heq₂ := hun₂ (γ₂, δ₂) ⟨u₂, v₂, he₂, hw₂, hw₂', hlt₂⟩
    change (code e₁).1 < (code e₂).1 ∨ ((code e₁).1 = (code e₂).1 ∧ (code e₁).2 < (code e₂).2)
    rw [← congrArg Prod.fst heq₁, ← congrArg Prod.snd heq₁,
        ← congrArg Prod.fst heq₂, ← congrArg Prod.snd heq₂]
    exact hlex.imp Ordinal.toZFSet_mem_toZFSet_iff.mp
      (fun ⟨heq, h⟩ ↦ ⟨Ordinal.toZFSet_injective heq, Ordinal.toZFSet_mem_toZFSet_iff.mp h⟩)
  have := isWellOrder_prod_lex_ord
  exact (isZFWellOrderable_iff_exists_wellOrder hM hEM).mpr
    ⟨R, hRM, hRiff ▸ hcode_inj.isWellOrder _⟩

/-- The image of a well-orderable domain `X` under any function `f ∈ M` into `C ∈ M` belongs to
`M`, is well-orderable in `M`, and injects into `C` in `M`. -/
theorem isZFWellOrderable_range_of_isFunc (hM : M.IsZFModel) (hXM : X ∈ M) (hCM : C ∈ M)
    (hfM : f ∈ M) (hwo : IsZFWellOrderable M X) (hf : ZFSet.IsFunc X C f) :
    let R := C.sep fun c ↦ ∃ x ∈ X, ZFSet.pair x c ∈ f
    R ∈ M ∧ IsZFWellOrderable M R ∧ CardLE M R C := by
  intro R; let htr := hM.isTransitiveClass
  have hRM : R ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨X, hXM⟩).and
      (ZFClass.isDef_pairMem_const hM ⟨f, hfM⟩ 0 1))).congr fun _ ↦
      ⟨fun ⟨x, hx, hxc⟩ ↦ ⟨⟨x, htr.mem_of_mem hXM hx⟩, hx, hxc⟩,
       fun ⟨x, hx, hxc⟩ ↦ ⟨x.1, hx, hxc⟩⟩).sep_mem htr hM.satisfiesComprehension hCM
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq
  let Rel : ZFSet.{u} → ZFSet.{u} → Prop := fun c b ↦
    ∃ x ∈ X, ZFSet.pair b x ∈ w ∧ ZFSet.pair x c ∈ f
  have hdRel : ZFClass.IsDef M 2 fun xs ↦ Rel (xs 0).1 (xs 1).1 :=
    (ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨X, hXM⟩).and
      ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 2 0).and
        (ZFClass.isDef_pairMem_const hM ⟨f, hfM⟩ 0 1)))).congr fun _ ↦
      ⟨fun ⟨x, hx, hbx, hxc⟩ ↦ ⟨⟨x, htr.mem_of_mem hXM hx⟩, hx, hbx, hxc⟩,
       fun ⟨x, hx, hbx, hxc⟩ ↦ ⟨x.1, hx, hbx, hxc⟩⟩
  obtain ⟨j, hjM, hj⟩ := hM.exists_isZFInjection_of_ord_rel hRM hξM hdRel
    (fun c hc ↦ let ⟨_, x, hx, hxc⟩ := ZFSet.mem_sep.mp hc
      let ⟨b, hb, hbx⟩ := hw.2.2 x hx; ⟨b, hb, x, hx, hbx, hxc⟩)
    (fun c₁ _ c₂ _ b hb ⟨x₁, hx₁, hbx₁, hx₁c₁⟩ ⟨x₂, _, hbx₂, hx₂c₂⟩ ↦
      (hf.2 x₁ hx₁).unique hx₁c₁ (((hw.1.2 b hb).unique hbx₁ hbx₂) ▸ hx₂c₂))
  exact ⟨hRM, isZFWellOrderable_of_cardLE hM hRM hξM (cardLE_iff.mpr ⟨j, hjM, hj⟩)
    (isZFWellOrderable_iff.mpr ⟨ξ, hξM, Equipotent.refl hM hξM⟩),
    cardLE_of_subset hM hRM hCM ZFSet.sep_subset⟩

/-! ### 1. Irreducible Proper Coloring and Chromatic Number on Well-Ordered Graphs -/

/-- Every graph in `M` on a well-orderable vertex set admits an irreducible proper vertex
coloring in `M`. -/
theorem wellOrderable_hasIrreducibleProperColoring (hM : M.IsZFModel) (hVM : V ∈ M)
    (hEM : E ∈ M) (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) :
    HasIrreducibleProperColoring M V E := by
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq; let htr := hM.isTransitiveClass
  let Eord := (ξ.toZFSet.prod ξ.toZFSet).sep fun p ↦ ∃ a b u v e,
    p = ZFSet.pair a b ∧ ZFSet.pair a u ∈ w ∧ ZFSet.pair b v ∈ w ∧ e ∈ E ∧ e = {u, v}
  have hEordM : Eord ∈ M := ((ZFClass.IsDef.ex (ZFClass.IsDef.ex (ZFClass.IsDef.ex
      (ZFClass.IsDef.ex (ZFClass.IsDef.ex
        (((ZFClass.zfDef_isPair.toIsDef hM).relabel ![4, 3, 5]).and
          ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 4 2).and
            ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 3 1).and
              ((ZFClass.IsDef.of_mem_const 0 ⟨E, hEM⟩).and
                ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![2, 1, 0])))))))))).congr fun _ ↦
      ⟨fun ⟨a, b, u, v, e, hp, hau, hbv, heE, heq⟩ ↦
        let h1 := ZFSet.pair_mem_prod.mp (hw.1.1 hau); let h2 := ZFSet.pair_mem_prod.mp (hw.1.1 hbv)
        ⟨⟨a, htr.mem_of_mem hξM h1.1⟩, ⟨b, htr.mem_of_mem hξM h2.1⟩,
          ⟨u, htr.mem_of_mem hVM h1.2⟩, ⟨v, htr.mem_of_mem hVM h2.2⟩,
          ⟨e, htr.mem_of_mem hEM heE⟩, hp, hau, hbv, heE, heq⟩,
       fun ⟨a, b, u, v, e, hp, hau, hbv, heE, heq⟩ ↦
        ⟨a.1, b.1, u.1, v.1, e.1, hp, hau, hbv, heE, heq⟩⟩).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hξM hξM)
  let used (u g η : ZFSet.{u}) : Prop :=
    ∃ w' ∈ u, ZFSet.pair w' u ∈ Eord ∧ ZFSet.pair w' η ∈ g
  let P (u g z : ZFSet.{u}) : Prop := ∀ η ∈ ξ.toZFSet, ¬ used u g η → z ∈ η
  have hdefP : ZFClass.IsDef M 3 fun xs ↦ P (xs 1).1 (xs 2).1 (xs 0).1 :=
    (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem_const 0 ⟨_, hξM⟩).imp
      ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem 0 3).and
        ((ZFClass.isDef_pairMem_const hM ⟨Eord, hEordM⟩ 0 3).and
          ((ZFClass.zfDef_pairMem.toIsDef hM).relabel ![0, 1, 4])))).not.imp
        (ZFClass.IsDef.of_mem 1 0)))).congr fun xs ↦
      ⟨fun h (η : M) hη hnu ↦ h η.1 hη fun ⟨w', hw', h1, h2⟩ ↦
        hnu ⟨⟨w', htr.mem_of_mem (xs 1).2 hw'⟩, hw', h1, h2⟩,
       fun h η hη hnu ↦ h ⟨η, htr.mem_of_mem hξM hη⟩ hη fun ⟨w', hw', h1, h2⟩ ↦
        hnu ⟨w'.1, hw', h1, h2⟩⟩
  obtain ⟨S, gOf, F, hFM, hS_eq, hgOf, _, hF_mem⟩ := exists_ord_subset_rec hM hξM hξM hdefP
  have hS_ord : ∀ α < ξ, ∃ γ ≤ α, S α = γ.toZFSet ∧ ¬ used α.toZFSet (gOf α) γ.toZFSet ∧
      ∀ δ < γ, used α.toZFSet (gOf α) δ.toZFSet := by
    intro α; induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hαξ
      let Aα : Set Ordinal.{u} := {δ | δ < ξ ∧ ¬ used α.toZFSet (gOf α) δ.toZFSet}
      have hα_in : α ∈ Aα := ⟨hαξ, fun ⟨w', hw', _, hw'α⟩ ↦ by
        obtain ⟨β, hβα, rfl, hSβ⟩ := (hgOf α w' hw' α.toZFSet).mp hw'α
        obtain ⟨γ, hγβ, hEq, _⟩ := ih β hβα (hβα.trans hαξ)
        exact (hγβ.trans_lt hβα).ne (Ordinal.toZFSet_injective (hEq.symm.trans hSβ.symm))⟩
      let γ := sInf Aα
      have hγ_mem : γ ∈ Aα := csInf_mem ⟨α, hα_in⟩
      refine ⟨γ, csInf_le' (s := Aα) hα_in, ?_, hγ_mem.2, fun δ hδγ ↦ by
        by_contra hnu; exact not_lt_of_ge (csInf_le' (s := Aα) ⟨hδγ.trans hγ_mem.1, hnu⟩) hδγ⟩
      ext z; rw [hS_eq α, ZFSet.mem_sep]
      refine ⟨fun ⟨_, hall⟩ ↦ hall γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ_mem.1)
          hγ_mem.2, fun hz ↦ ?_⟩
      obtain ⟨ε, hεγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hεγ.trans hγ_mem.1), fun η hη hnu ↦ ?_⟩
      obtain ⟨δ, hδξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hεγ.trans_le (csInf_le' (s := Aα) ⟨hδξ, hnu⟩))
  have hF_func : ZFSet.IsFunc ξ.toZFSet ξ.toZFSet F := ⟨fun p hp ↦ by
      obtain ⟨α, hαξ, rfl⟩ := (hF_mem p).mp hp; obtain ⟨γ, hγα, hEq, _⟩ := hS_ord α hαξ
      exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hαξ,
        hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγα.trans_lt hαξ)⟩,
    fun a ha ↦ by
      obtain ⟨α, hαξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      refine ⟨S α, (hF_mem _).mpr ⟨α, hαξ, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨β, _, hp⟩ := (hF_mem _).mp hy
      exact (ZFSet.pair_injective hp).2.trans
        (congrArg S (Ordinal.toZFSet_injective (ZFSet.pair_injective hp).1.symm))⟩
  let winv := ZFClass.zfInv V ξ.toZFSet w
  have hwinv := ZFClass.zfInv_isZFBijection hw
  let col := ZFClass.zfComp V ξ.toZFSet winv F
  have hcolM : col ∈ M := hM.zfComp_mem hVM hξM hξM (hM.zfInv_mem hξM hVM hwM) hFM hwinv.1.1
  have hcolF : ZFSet.IsFunc V ξ.toZFSet col := ZFClass.zfComp_isFunc hwinv.1 hF_func
  let C := ξ.toZFSet.sep fun c ↦ ∃ v ∈ V, ZFSet.pair v c ∈ col
  have hCM : C ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨V, hVM⟩).and
      (ZFClass.isDef_pairMem_const hM ⟨col, hcolM⟩ 0 1))).congr fun _ ↦
      ⟨fun ⟨v, hv, hvc⟩ ↦ ⟨⟨v, htr.mem_of_mem hVM hv⟩, hv, hvc⟩,
       fun ⟨v, hv, hvc⟩ ↦ ⟨v.1, hv, hvc⟩⟩).sep_mem htr hM.satisfiesComprehension hξM
  have hcolC : ZFSet.IsFunc V C col := ⟨fun p hp ↦ by
    obtain ⟨v, hv, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hcolF.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨hv, ZFSet.mem_sep.mpr ⟨hc, v, hv, hp⟩⟩, hcolF.2⟩
  have hpair_col : ∀ α < ξ, ∀ u ∈ V, ZFSet.pair α.toZFSet u ∈ w →
      ZFSet.pair u (S α) ∈ col := fun α hαξ u hu hαu ↦
    ZFClass.mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hu, (ZFSet.pair_mem_prod.mp (hF_func.1 ((hF_mem _).mpr ⟨α, hαξ, rfl⟩))).2⟩,
      u, α.toZFSet, S α, rfl, ZFClass.mem_zfInv_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hu, Ordinal.toZFSet_mem_toZFSet_iff.mpr hαξ⟩, u, α.toZFSet, rfl, hαu⟩,
      (hF_mem _).mpr ⟨α, hαξ, rfl⟩⟩
  have hEord_mk : ∀ {β α : Ordinal.{u}} {u v : ZFSet.{u}}, β < ξ → α < ξ →
      ZFSet.pair β.toZFSet u ∈ w → ZFSet.pair α.toZFSet v ∈ w → ({u, v} : ZFSet.{u}) ∈ E →
      ZFSet.pair β.toZFSet α.toZFSet ∈ Eord := fun {β α u v} hβ hα hβu hαv huv ↦
    ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα⟩,
      β.toZFSet, α.toZFSet, u, v, {u, v}, rfl, hβu, hαv, huv, rfl⟩
  refine hasIrreducibleProperColoring_iff.mpr ⟨C, col, isZFIrreducibleColoring_iff.mpr
    ⟨isZFProperVertexColoring_iff.mpr ⟨hCM, hcolM, hcolC, fun u hu v hv huv c huc hvc ↦ ?_⟩,
      fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩⟩
  · obtain ⟨au, hau, hwu⟩ := hw.2.2 u hu; obtain ⟨av, hav, hwv⟩ := hw.2.2 v hv
    obtain ⟨α, hαξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hau
    obtain ⟨β, hβξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hav
    have hSu : S α = c := (hcolF.2 u hu).unique (hpair_col α hαξ u hu hwu) huc
    have hSv : S β = c := (hcolF.2 v hv).unique (hpair_col β hβξ v hv hwv) hvc
    have hαβ : α ≠ β := fun h ↦ singleton_notMem_edges hG u
      (((hw.1.2 _ hau).unique hwu (h ▸ hwv)) ▸ huv)
    rcases lt_or_gt_of_ne hαβ with hlt | hgt
    · obtain ⟨γ, _, hEq, hnu, _⟩ := hS_ord β hβξ
      exact hnu ⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, hEord_mk hαξ hβξ hwu hwv huv,
        (hgOf β α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) _).mpr
          ⟨α, hlt, rfl, hEq.symm.trans (hSv.trans hSu.symm)⟩⟩
    · obtain ⟨γ, _, hEq, hnu, _⟩ := hS_ord α hαξ
      exact hnu ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt,
        hEord_mk hβξ hαξ hwv hwu (upair_comm_local u v ▸ huv),
        (hgOf α β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) _).mpr
          ⟨β, hgt, rfl, hEq.symm.trans (hSu.trans hSv.symm)⟩⟩
  · obtain ⟨hc₁ξ, v₁, hv₁, hv₁c₁⟩ := ZFSet.mem_sep.mp hc₁
    obtain ⟨hc₂ξ, v₂, hv₂, hv₂c₂⟩ := ZFSet.mem_sep.mp hc₂
    obtain ⟨δ₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc₁ξ
    obtain ⟨δ₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc₂ξ
    have hstep_irr : ∀ {d₁ d₂ : Ordinal.{u}} {x : ZFSet.{u}}, d₁ < d₂ → x ∈ V →
        ZFSet.pair x d₂.toZFSet ∈ col → ∃ u ∈ V, ({u, x} : ZFSet.{u}) ∈ E ∧
          ZFSet.pair u d₁.toZFSet ∈ col := fun {d₁ d₂ x} hlt hx hxd₂ ↦ by
      obtain ⟨ax, hax, hwx⟩ := hw.2.2 x hx; obtain ⟨α, hαξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hax
      have hSα : S α = d₂.toZFSet := (hcolF.2 x hx).unique (hpair_col α hαξ x hx hwx) hxd₂
      obtain ⟨γ, _, hEq, _, hprev⟩ := hS_ord α hαξ
      obtain rfl : γ = d₂ := Ordinal.toZFSet_injective (hEq.symm.trans hSα)
      obtain ⟨w', hw'α, hEo, hw'g⟩ := hprev d₁ hlt
      obtain ⟨β, hβα, rfl, hSβ⟩ := (hgOf α w' hw'α d₁.toZFSet).mp hw'g
      obtain ⟨_, a', b', u', x', e, hp, hau', hbx', heE, heqE⟩ := ZFSet.mem_sep.mp hEo
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      have hu'V : u' ∈ V := (ZFSet.pair_mem_prod.mp (hw.1.1 hau')).2
      exact ⟨u', hu'V, ((hw.1.2 _ hax).unique hbx' hwx) ▸ heqE ▸ heE,
        hSβ ▸ hpair_col β (hβα.trans hαξ) u' hu'V hau'⟩
    rcases lt_or_gt_of_ne (fun h : δ₁ = δ₂ ↦ hne (congrArg Ordinal.toZFSet h)) with hlt | hgt
    · obtain ⟨u, hu, huvE, hud₁⟩ := hstep_irr hlt hv₂ hv₂c₂
      exact ⟨u, hu, v₂, hv₂, huvE, Or.inl hud₁, Or.inr hv₂c₂⟩
    · obtain ⟨u, hu, huvE, hud₂⟩ := hstep_irr hgt hv₁ hv₁c₁
      exact ⟨u, hu, v₁, hv₁, huvE, Or.inr hud₂, Or.inl hv₁c₁⟩

private theorem exists_least_colorSet_of_kernel (hM : M.IsZFModel) (hXM : X ∈ M)
    (hwo : IsZFWellOrderable M X) {K : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop} (hKid : K (· = ·))
    (hKcongr : ∀ {E₁ E₂ : ZFSet.{u} → ZFSet.{u} → Prop},
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, E₁ x₁ x₂ ↔ E₂ x₁ x₂) → K E₁ → K E₂) :
    let P := fun C ↦ ∃ f, C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc X C f ∧
      K (fun x₁ x₂ ↦ ∃ c, ZFSet.pair x₁ c ∈ f ∧ ZFSet.pair x₂ c ∈ f)
    ∃ C ∈ M, P C ∧ ∀ C' ∈ M, P C' → CardLE M C C' := by
  intro P
  have hPX : P X := by
    refine ⟨ZFClass.zfId X, hXM, hM.zfId_mem hXM, (ZFClass.zfId_isZFBijection X).1,
      hKcongr (fun x₁ hx₁ x₂ hx₂ ↦ ⟨fun hEq ↦ ⟨x₁, mem_zfId_iff_local.mpr ⟨x₁, hx₁, rfl⟩,
        mem_zfId_iff_local.mpr ⟨x₁, hx₁, congrArg (ZFSet.pair · x₁) hEq.symm⟩⟩,
        fun ⟨c, h₁, h₂⟩ ↦ ?_⟩) hKid⟩
    obtain ⟨u₁, _, hp₁⟩ := mem_zfId_iff_local.mp h₁
    obtain ⟨u₂, _, hp₂⟩ := mem_zfId_iff_local.mp h₂
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁; obtain ⟨rfl, hcEq⟩ := ZFSet.pair_injective hp₂
    exact hcEq
  have hred : ∀ {C'}, C' ∈ M → P C' →
      ∃ μ : Ordinal.{u}, μ.toZFSet ∈ M ∧ P μ.toZFSet ∧ CardLE M μ.toZFSet C' := by
    rintro C' hC'M ⟨f, _, hfM, hf, hKf⟩
    obtain ⟨hRM, hwoR, hRC'⟩ := isZFWellOrderable_range_of_isFunc hM hXM hC'M hfM hwo hf
    let R := C'.sep fun c ↦ ∃ x ∈ X, ZFSet.pair x c ∈ f
    obtain ⟨μ, hμM, heqR⟩ := isZFWellOrderable_iff.mp hwoR
    obtain ⟨b, hbM, hb⟩ := equipotent_iff.mp heqR
    let binv := ZFClass.zfInv R μ.toZFSet b
    have hbinv := ZFClass.zfInv_isZFBijection hb
    have hfR : ZFSet.IsFunc X R f := ⟨fun p hp ↦ by
      obtain ⟨x, hx, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.mem_sep.mpr ⟨hc, x, hx, hp⟩⟩, hf.2⟩
    let f' := ZFClass.zfComp X μ.toZFSet f binv
    have hf'M : f' ∈ M := hM.zfComp_mem hXM hRM hμM hfM (hM.zfInv_mem hμM hRM hbM) hfR.1
    refine ⟨μ, hμM, ⟨f', hμM, hf'M, ZFClass.zfComp_isFunc hfR hbinv.1,
      hKcongr (fun x₁ _ x₂ _ ↦ ⟨fun ⟨c, h₁, h₂⟩ ↦ ?_, fun ⟨d, h₁, h₂⟩ ↦ ?_⟩) hKf⟩,
      heqR.cardLE.trans hM hμM hRM hC'M hRC'⟩
    · obtain ⟨d, hcd, _⟩ := hbinv.1.2 c (ZFSet.pair_mem_prod.mp (hfR.1 h₁)).2
      have hdμ := (ZFSet.pair_mem_prod.mp (hbinv.1.1 hcd)).2
      exact ⟨d, ZFClass.mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hfR.1 h₁)).1, hdμ⟩, x₁, c, d, rfl, h₁, hcd⟩,
        ZFClass.mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hfR.1 h₂)).1, hdμ⟩, x₂, c, d, rfl, h₂, hcd⟩⟩
    · obtain ⟨_, a₁, c₁, d₁, hp₁, hxc₁, hc₁d⟩ := ZFClass.mem_zfComp_iff.mp h₁
      obtain ⟨_, a₂, c₂, d₂, hp₂, hxc₂, hc₂d⟩ := ZFClass.mem_zfComp_iff.mp h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₁; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp₂
      exact ⟨c₁, hxc₁, (hbinv.2.1 c₁ (ZFSet.pair_mem_prod.mp (hfR.1 hxc₁)).2
        c₂ (ZFSet.pair_mem_prod.mp (hfR.1 hxc₂)).2 d hc₁d hc₂d) ▸ hxc₂⟩
  obtain ⟨μ₀, hμ₀M, hPμ₀, _⟩ := hred hXM hPX
  let OrdS : Set Ordinal.{u} := {κ | κ.toZFSet ∈ M ∧ P κ.toZFSet}
  let κ₀ := sInf OrdS
  obtain ⟨hκ₀M, hPκ₀⟩ : κ₀ ∈ OrdS := csInf_mem ⟨μ₀, hμ₀M, hPμ₀⟩
  refine ⟨κ₀.toZFSet, hκ₀M, hPκ₀, fun C' hC'M hPC' ↦ ?_⟩
  obtain ⟨μ, hμM, hPμ, hμC'⟩ := hred hC'M hPC'
  have hsub : κ₀.toZFSet ⊆ μ.toZFSet := fun z hz ↦ by
    obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans_le (csInf_le' (s := OrdS) ⟨hμM, hPμ⟩))
  exact (cardLE_of_subset hM hκ₀M hμM hsub).trans hM hκ₀M hμM hC'M hμC'

/-- Every graph in `M` on a well-orderable vertex set has a chromatic number in `M`. -/
theorem wellOrderable_hasChromaticNumber (hM : M.IsZFModel) (hVM : V ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : HasChromaticNumber M V E := by
  let K : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop :=
    fun Rel ↦ ∀ u ∈ V, ∀ v ∈ V, ({u, v} : ZFSet.{u}) ∈ E → ¬ Rel u v
  have hiff : ∀ C, IsZFProperVertexColorable M V E C ↔
      ∃ f, C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧
        K (fun x₁ x₂ ↦ ∃ c, ZFSet.pair x₁ c ∈ f ∧ ZFSet.pair x₂ c ∈ f) := fun C ↦ by
    simp only [isZFProperVertexColorable_iff, isZFProperVertexColoring_iff, K]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
        imp_congr_right fun _ ↦ ⟨fun h ⟨c, h1, h2⟩ ↦ h c h1 h2, fun h c h1 h2 ↦ h ⟨c, h1, h2⟩⟩
  obtain ⟨C, hCM, hPC, hmin⟩ := exists_least_colorSet_of_kernel hM hVM hwo (K := K)
    (fun u _ _ _ huv hEq ↦ singleton_notMem_edges hG u (hEq ▸ huv))
    (fun hcongr hK u hu v hv huv hR ↦ hK u hu v hv huv ((hcongr u hu v hv).mpr hR))
  exact (hasChromaticNumber_iff_of_isZFModel hM).mpr
    ⟨C, hCM, (hiff C).mpr hPC, fun C' hC'M hC' ↦ hmin C' hC'M ((hiff C').mp hC')⟩

/-! ### 2. Delhommé–Morillon Non-Disjointness Lemma -/

/-- If `A` is nonempty and admits no surjection from `X` in `M`, then for any mapping `f ∈ M`
assigning to each `a ∈ A` a nonempty subset of `X`, two distinct elements of `A` have
intersecting images under `f`. -/
theorem exists_ne_inter_nonempty_of_no_surjection_of_isFunc (hM : M.IsZFModel)
    (hXM : X ∈ M) (hAM : A ∈ M) (hAne : A.Nonempty)
    (hnoSurj : ¬ ∃ g ∈ M, ZFSet.IsFunc X A g ∧ ∀ a ∈ A, ∃ x ∈ X, ZFSet.pair x a ∈ g)
    (hfM : f ∈ M) (hf : ZFSet.IsFunc A Y f)
    (hval : ∀ a ∈ A, ∀ S, ZFSet.pair a S ∈ f → S ⊆ X ∧ S.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ Sa Sb,
      ZFSet.pair a Sa ∈ f ∧ ZFSet.pair b Sb ∈ f ∧ (Sa ∩ Sb).Nonempty := by
  by_contra hdisj; push Not at hdisj
  obtain ⟨a₀, ha₀⟩ := hAne; let htr := hM.isTransitiveClass
  have ha₀M : a₀ ∈ M := htr.mem_of_mem hAM ha₀
  let hit (x a : ZFSet.{u}) : Prop := ∃ S, ZFSet.pair a S ∈ f ∧ x ∈ S
  let anyHit (x : ZFSet.{u}) : Prop := ∃ b ∈ A, hit x b
  let g := (X.prod A).sep fun p ↦ ∃ x a, x ∈ X ∧ a ∈ A ∧ p = ZFSet.pair x a ∧
    (hit x a ∨ (¬ anyHit x ∧ a = a₀))
  have hdefHit : ∀ {n : ℕ} (xi ai : Fin n),
      ZFClass.IsDef M n fun xs ↦ hit (xs xi).1 (xs ai).1 := fun xi ai ↦
    (ZFClass.IsDef.ex ((ZFClass.isDef_pairMem_const hM ⟨f, hfM⟩ ai.succ 0).and
      (ZFClass.IsDef.of_mem xi.succ 0))).congr fun _ ↦
      ⟨fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, ZFClass.pair_right_mem_of_isTransitive htr
          (htr.mem_of_mem hfM h1)⟩, h1, h2⟩, fun ⟨S, h1, h2⟩ ↦ ⟨S.1, h1, h2⟩⟩
  have hdefAny : ∀ {n : ℕ} (xi : Fin n), ZFClass.IsDef M n fun xs ↦ anyHit (xs xi).1 := fun xi ↦
    (ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨A, hAM⟩).and (hdefHit xi.succ 0))).congr
      fun _ ↦ ⟨fun ⟨b, hb, hh⟩ ↦ ⟨⟨b, htr.mem_of_mem hAM hb⟩, hb, hh⟩,
        fun ⟨b, hb, hh⟩ ↦ ⟨b.1, hb, hh⟩⟩
  have hgM : g ∈ M := ((ZFClass.IsDef.ex (ZFClass.IsDef.ex
      ((ZFClass.IsDef.of_mem_const 1 ⟨X, hXM⟩).and ((ZFClass.IsDef.of_mem_const 0 ⟨A, hAM⟩).and
        (((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and ((hdefHit 1 0).or
          ((hdefAny 1).not.and (ZFClass.IsDef.of_const_eq 0 ⟨a₀, ha₀M⟩)))))))).congr fun _ ↦
      ⟨fun ⟨x, a, hx, ha, hp, hc⟩ ↦
        ⟨⟨x, htr.mem_of_mem hXM hx⟩, ⟨a, htr.mem_of_mem hAM ha⟩, hx, ha, hp, hc⟩,
       fun ⟨x, a, hx, ha, hp, hc⟩ ↦ ⟨x.1, a.1, hx, ha, hp, hc⟩⟩).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hXM hAM)
  have hhit_uniq : ∀ x, ∀ a₁ ∈ A, ∀ a₂ ∈ A, hit x a₁ → hit x a₂ → a₁ = a₂ := by
    rintro x a₁ ha₁ a₂ ha₂ ⟨S₁, h₁, hx₁⟩ ⟨S₂, h₂, hx₂⟩; by_contra hne
    exact hdisj a₁ ha₁ a₂ ha₂ hne S₁ S₂ h₁ h₂ ⟨x, ZFSet.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hgF : ZFSet.IsFunc X A g := ⟨ZFSet.sep_subset, fun x hx ↦ by
    by_cases hh : anyHit x
    · obtain ⟨a, haA, hxa⟩ := hh
      refine ⟨a, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, haA⟩,
          x, a, hx, haA, rfl, Or.inl hxa⟩, fun a' ha' ↦ ?_⟩
      obtain ⟨_, x', b, _, hbA, hp, hcase⟩ := ZFSet.mem_sep.mp ha'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      exact hcase.elim (hhit_uniq x a' hbA a haA · hxa) (fun ⟨hna, _⟩ ↦ (hna ⟨a, haA, hxa⟩).elim)
    · refine ⟨a₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, ha₀⟩,
          x, a₀, hx, ha₀, rfl, Or.inr ⟨hh, rfl⟩⟩, fun a' ha' ↦ ?_⟩
      obtain ⟨_, x', b, _, hbA, hp, hcase⟩ := ZFSet.mem_sep.mp ha'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
      exact hcase.elim (fun hxb ↦ (hh ⟨a', hbA, hxb⟩).elim) (·.2)⟩
  refine hnoSurj ⟨g, hgM, hgF, fun a haA ↦ ?_⟩
  obtain ⟨Sa, haSa, _⟩ := hf.2 a haA; obtain ⟨hSaX, x, hxSa⟩ := hval a haA Sa haSa
  exact ⟨x, hSaX hxSa, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hSaX hxSa, haA⟩,
    x, a, hSaX hxSa, haA, rfl, Or.inl ⟨Sa, haSa, hxSa⟩⟩⟩

/-- Delhommé–Morillon lemma in `M`: for nonempty `A` with no surjection `X → A` in `M`, any
`f ∈ M` mapping `A` into `X.powerset.sep (· ∈ M) \ {∅}` sends two distinct elements of `A` to
intersecting subsets of `X`. -/
theorem exists_ne_inter_nonempty_of_no_surjection (hM : M.IsZFModel)
    (hXM : X ∈ M) (hAM : A ∈ M) (hAne : A.Nonempty)
    (hnoSurj : ¬ ∃ g ∈ M, ZFSet.IsFunc X A g ∧ ∀ a ∈ A, ∃ x ∈ X, ZFSet.pair x a ∈ g)
    (hfM : f ∈ M) (hf : ZFSet.IsFunc A (X.powerset.sep (· ∈ M) \ {∅}) f) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ Sa Sb,
      ZFSet.pair a Sa ∈ f ∧ ZFSet.pair b Sb ∈ f ∧ (Sa ∩ Sb).Nonempty :=
  exists_ne_inter_nonempty_of_no_surjection_of_isFunc hM hXM hAM hAne hnoSurj hfM hf
    fun _ _ S haS ↦ by
      obtain ⟨hpow, hne⟩ := ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp (hf.1 haS)).2
      refine ⟨ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hpow).1, ?_⟩
      by_contra hemp
      exact hne (ZFSet.mem_singleton.mpr (ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hemp ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩))

/-! ### 3. Chromatic Index, Distinguishing Number, $K_2$ Counterexample, and Distinguishing Index -/

/-- Every graph in `M` on a well-orderable vertex set has a chromatic index in `M`. -/
theorem wellOrderable_hasChromaticIndex (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : HasChromaticIndex M V E := by
  have hwoE := isZFWellOrderable_edges hM hVM hEM hG hwo
  let K : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop := fun Rel ↦
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (∃ v ∈ V, v ∈ e₁ ∧ v ∈ e₂) → ¬ Rel e₁ e₂
  have hiff : ∀ C, IsZFProperEdgeColorable M V E C ↔
      ∃ f, C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧
        K (fun x₁ x₂ ↦ ∃ c, ZFSet.pair x₁ c ∈ f ∧ ZFSet.pair x₂ c ∈ f) := fun C ↦ by
    simp only [isZFProperEdgeColorable_iff, isZFProperEdgeColoring_iff, K]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦
        imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
          ⟨fun h ⟨c, h1, h2⟩ ↦ h c h1 h2, fun h c h1 h2 ↦ h ⟨c, h1, h2⟩⟩
  obtain ⟨C, hCM, hPC, hmin⟩ := exists_least_colorSet_of_kernel hM hEM hwoE (K := K)
    (fun _ _ _ _ hne _ hEq ↦ hne hEq)
    (fun hcongr hK e₁ he₁ e₂ he₂ hne hinc hR ↦
      hK e₁ he₁ e₂ he₂ hne hinc ((hcongr e₁ he₁ e₂ he₂).mpr hR))
  exact (hasChromaticIndex_iff_of_isZFModel hM).mpr
    ⟨C, hCM, (hiff C).mpr hPC, fun C' hC'M hC' ↦ hmin C' hC'M ((hiff C').mp hC')⟩

/-- Every graph in `M` on a well-orderable vertex set has a distinguishing number in `M`. -/
theorem wellOrderable_hasDistinguishingNumber (hM : M.IsZFModel) (hVM : V ∈ M)
    (hwo : IsZFWellOrderable M V) : HasDistinguishingNumber M V E := by
  let K : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop := fun Rel ↦
    ∀ φ, IsZFAutomorphism M V E φ →
      (∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ → Rel u v) → φ = ZFClass.zfId V
  have hiff : ∀ C, IsZFDistinguishingVertexColorable M V E C ↔
      ∃ f, C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc V C f ∧
        K (fun x₁ x₂ ↦ ∃ c, ZFSet.pair x₁ c ∈ f ∧ ZFSet.pair x₂ c ∈ f) := fun C ↦ by
    simp only [isZFDistinguishingVertexColorable_iff, isZFDistinguishingVertexColoring_iff, K]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hf ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦
        imp_congr_left (forall₂_congr fun u hu ↦ forall₂_congr fun v _ ↦
          imp_congr_right fun _ ↦ ?_)
    obtain ⟨c₀, huc₀, hun⟩ := hf.2 u hu
    exact ⟨fun h ↦ ⟨c₀, huc₀, h c₀ huc₀⟩, fun ⟨c, huc, hvc⟩ c' huc' ↦
      (hun c' huc').trans (hun c huc).symm ▸ hvc⟩
  have hKid : K (· = ·) := fun φ hφ hpres ↦ by
    obtain ⟨_, hbij, _⟩ := isZFAutomorphism_iff.mp hφ
    ext p; rw [mem_zfId_iff_local]
    refine ⟨fun hp ↦ ?_, fun ⟨u, hu, hp⟩ ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hbij.1.1 hp)
      exact ⟨u, hu, congrArg (ZFSet.pair u) (hpres u hu v hv hp).symm⟩
    · obtain ⟨v, huv, _⟩ := hbij.1.2 u hu
      exact hp ▸ (hpres u hu v (ZFSet.pair_mem_prod.mp (hbij.1.1 huv)).2 huv ▸ huv)
  obtain ⟨C, hCM, hPC, hmin⟩ := exists_least_colorSet_of_kernel hM hVM hwo (K := K) hKid
    (fun hcongr hK φ hφ hpres ↦
      hK φ hφ fun u hu v hv huv ↦ (hcongr u hu v hv).mpr (hpres u hu v hv huv))
  exact (hasDistinguishingNumber_iff_of_isZFModel hM).mpr
    ⟨C, hCM, (hiff C).mpr hPC, fun C' hC'M hC' ↦ hmin C' hC'M ((hiff C').mp hC')⟩

/-- Vertex set `{∅, {∅}}` of the two-vertex complete graph $K_2$ in `ZFSet`. -/
def k2Verts : ZFSet.{u} := {∅, {∅}}
theorem k2Verts_def : k2Verts.{u} = {∅, {∅}} := by rfl
@[simp, grind =] theorem mem_k2Verts {x : ZFSet.{u}} :
    x ∈ k2Verts.{u} ↔ x = ∅ ∨ x = {∅} := by simp [k2Verts_def]

/-- Edge set `{{∅, {∅}}}` of the two-vertex complete graph $K_2$ in `ZFSet`. -/
def k2Edges : ZFSet.{u} := {{∅, {∅}}}
theorem k2Edges_def : k2Edges.{u} = {{∅, {∅}}} := by rfl
@[simp, grind =] theorem mem_k2Edges {e : ZFSet.{u}} :
    e ∈ k2Edges.{u} ↔ e = {∅, {∅}} := by simp [k2Edges_def]

private lemma empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  exact ZFSet.notMem_empty ∅ (Eq.mp (congrArg ((∅ : ZFSet.{u}) ∈ ·) h.symm) hm)

/-- `k2Verts` belongs to every transitive $\mathsf{ZF}$ model `M`. -/
theorem k2Verts_mem (hM : M.IsZFModel) : k2Verts.{u} ∈ M :=
  let hrud := hM.isRudimentaryClosed
  hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem)

/-- `k2Edges` belongs to every transitive $\mathsf{ZF}$ model `M`. -/
theorem k2Edges_mem (hM : M.IsZFModel) : k2Edges.{u} ∈ M :=
  hM.isRudimentaryClosed.singleton_mem (k2Verts_mem hM)

/-- `(k2Verts, k2Edges)` is a valid simple graph in `ZFSet`. -/
theorem isZFGraph_k2 : IsZFGraph k2Verts.{u} k2Edges.{u} :=
  isZFGraph_iff.mpr fun _ he ↦ ⟨∅, mem_k2Verts.mpr (.inl rfl),
    {∅}, mem_k2Verts.mpr (.inr rfl), empty_ne_singleton_empty, mem_k2Edges.mp he⟩

/-- `(k2Verts, k2Edges)` is connected. -/
theorem isZFConnected_k2 : IsZFConnected k2Verts.{u} k2Edges.{u} := by
  let v₀ : ↥k2Verts.{u} := ⟨∅, mem_k2Verts.mpr (.inl rfl)⟩
  let v₁ : ↥k2Verts.{u} := ⟨{∅}, mem_k2Verts.mpr (.inr rfl)⟩
  have hadj : (zfSimpleGraph k2Verts.{u} k2Edges.{u}).Adj v₀ v₁ := zfSimpleGraph_adj.mpr
    ⟨fun h ↦ empty_ne_singleton_empty (congrArg Subtype.val h), mem_k2Edges.mpr rfl⟩
  rw [isZFConnected_iff, SimpleGraph.connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨v₀⟩⟩
  rcases mem_k2Verts.mp x.2 with hx | hx <;> rcases mem_k2Verts.mp y.2 with hy | hy
  · exact Subtype.ext (hx.trans hy.symm) ▸ SimpleGraph.Reachable.refl _
  · exact (Subtype.ext hx : x = v₀) ▸ (Subtype.ext hy : y = v₁) ▸ hadj.reachable
  · exact (Subtype.ext hx : x = v₁) ▸ (Subtype.ext hy : y = v₀) ▸ hadj.symm.reachable
  · exact Subtype.ext (hx.trans hy.symm) ▸ SimpleGraph.Reachable.refl _

/-- `k2Verts` is well-orderable in every transitive $\mathsf{ZF}$ model `M`. -/
theorem isZFWellOrderable_k2Verts (hM : M.IsZFModel) : IsZFWellOrderable M k2Verts.{u} := by
  have h2Eq : ((2 : ℕ) : Ordinal.{u}).toZFSet = k2Verts.{u} := by
    have h1 : ((1 : ℕ) : Ordinal.{u}).toZFSet = {∅} := by
      rw [Nat.cast_one, ← zero_add (1 : Ordinal.{u}), Ordinal.toZFSet_add_one,
        Ordinal.toZFSet_zero]; ext z; simp
    rw [show ((2 : ℕ) : Ordinal.{u}) = ((1 : ℕ) : Ordinal.{u}) + 1 by norm_num,
      Ordinal.toZFSet_add_one, h1, k2Verts_def]; ext z; simp [or_comm]
  exact isZFWellOrderable_iff.mpr ⟨(2 : ℕ), hM.isRudimentaryClosed.natCast_toZFSet_mem 2,
    h2Eq.symm ▸ Equipotent.refl hM (k2Verts_mem hM)⟩

/-- No edge coloring of `(k2Verts, k2Edges)` is distinguishing in any transitive $\mathsf{ZF}$
model `M`, because the vertex-swap automorphism fixes the unique edge. -/
theorem not_isZFDistinguishingEdgeColoring_k2 (hM : M.IsZFModel) (C f : ZFSet.{u}) :
    ¬ IsZFDistinguishingEdgeColoring M k2Verts.{u} k2Edges.{u} C f := by
  rintro hdist; obtain ⟨_, _, _, hbreak⟩ := isZFDistinguishingEdgeColoring_iff.mp hdist
  let hrud := hM.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  let φ : ZFSet.{u} := {ZFSet.pair ∅ {∅}, ZFSet.pair {∅} ∅}
  have hφM : φ ∈ M := hrud.upair_mem (hrud.pair_mem h0M h1M) (hrud.pair_mem h1M h0M)
  have hmemφ : ∀ {a b : ZFSet.{u}}, ZFSet.pair a b ∈ φ ↔
      (a = ∅ ∧ b = {∅}) ∨ (a = {∅} ∧ b = ∅) := by
    intro a b; simp only [φ, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj]
  have hφAut : IsZFAutomorphism M k2Verts.{u} k2Edges.{u} φ := by
    refine isZFAutomorphism_iff.mpr ⟨hφM, ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩,
      fun a₁ _ a₂ _ b h₁ h₂ ↦ ?_, fun b hb ↦ ?_⟩, fun u _ v _ u' _ v' _ huu' hvv' ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.mp hp with rfl | hp'
      · exact ZFSet.pair_mem_prod.mpr ⟨mem_k2Verts.mpr (.inl rfl), mem_k2Verts.mpr (.inr rfl)⟩
      · exact ZFSet.mem_singleton.mp hp' ▸
          ZFSet.pair_mem_prod.mpr ⟨mem_k2Verts.mpr (.inr rfl), mem_k2Verts.mpr (.inl rfl)⟩
    · rcases mem_k2Verts.mp ha with rfl | rfl
      · exact ⟨{∅}, hmemφ.mpr (.inl ⟨rfl, rfl⟩), fun y hy ↦
          (hmemφ.mp hy).elim (·.2) (fun ⟨h01, _⟩ ↦ (empty_ne_singleton_empty h01).elim)⟩
      · exact ⟨∅, hmemφ.mpr (.inr ⟨rfl, rfl⟩), fun y hy ↦
          (hmemφ.mp hy).elim (fun ⟨h10, _⟩ ↦ (empty_ne_singleton_empty h10.symm).elim) (·.2)⟩
    · rcases hmemφ.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmemφ.mp h₂ with ⟨rfl, hbEq⟩ | ⟨rfl, hbEq⟩
      · rfl
      · exact (empty_ne_singleton_empty hbEq.symm).elim
      · exact (empty_ne_singleton_empty hbEq).elim
      · rfl
    · rcases mem_k2Verts.mp hb with rfl | rfl
      · exact ⟨{∅}, mem_k2Verts.mpr (.inr rfl), hmemφ.mpr (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨∅, mem_k2Verts.mpr (.inl rfl), hmemφ.mpr (.inl ⟨rfl, rfl⟩)⟩
    · rcases hmemφ.mp huu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hmemφ.mp hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_false (singleton_notMem_edges isZFGraph_k2 _)
          (singleton_notMem_edges isZFGraph_k2 _)
      · exact iff_of_eq (congrArg (· ∈ k2Edges.{u}) (upair_comm_local _ _))
      · exact iff_of_eq (congrArg (· ∈ k2Edges.{u}) (upair_comm_local _ _))
      · exact iff_of_false (singleton_notMem_edges isZFGraph_k2 _)
          (singleton_notMem_edges isZFGraph_k2 _)
  have hpres : ∀ u ∈ k2Verts.{u}, ∀ v ∈ k2Verts.{u}, ∀ u' ∈ k2Verts.{u}, ∀ v' ∈ k2Verts.{u},
      ({u, v} : ZFSet.{u}) ∈ k2Edges.{u} → ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
      ∀ c, ZFSet.pair ({u, v} : ZFSet.{u}) c ∈ f → ZFSet.pair ({u', v'} : ZFSet.{u}) c ∈ f := by
    intro u _ v _ u' _ v' _ huvE huu' hvv' c hc
    rcases hmemφ.mp huu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hmemφ.mp hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (singleton_notMem_edges isZFGraph_k2 _ huvE).elim
    · exact upair_comm_local _ _ ▸ hc
    · exact upair_comm_local _ _ ▸ hc
    · exact (singleton_notMem_edges isZFGraph_k2 _ huvE).elim
  have hmemId : ZFSet.pair (∅ : ZFSet.{u}) {∅} ∈ ZFClass.zfId k2Verts.{u} :=
    hbreak φ hφAut hpres ▸ hmemφ.mpr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨w, _, hwEq⟩ := mem_zfId_iff_local.mp hmemId
  exact empty_ne_singleton_empty
    ((ZFSet.pair_injective hwEq).1.trans (ZFSet.pair_injective hwEq).2.symm)

/-- The well-ordered connected two-vertex complete graph `(k2Verts, k2Edges)` has no
distinguishing index in any transitive $\mathsf{ZF}$ model `M`. -/
theorem not_hasDistinguishingIndex_k2 (hM : M.IsZFModel) :
    ¬ HasDistinguishingIndex M k2Verts.{u} k2Edges.{u} := by
  rw [hasDistinguishingIndex_iff_of_isZFModel hM]
  rintro ⟨C, _, hcol, _⟩; obtain ⟨f, hf⟩ := isZFDistinguishingEdgeColorable_iff.mp hcol
  exact not_isZFDistinguishingEdgeColoring_k2 hM C f hf

/-- Every graph in `M` on a well-orderable vertex set with no isolated edge and at most one
isolated vertex has a distinguishing index in `M`. -/
theorem wellOrderable_hasDistinguishingIndex (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V)
    (hnoIsoEdge : ¬ (zfSimpleGraph V E).HasIsolatedEdge)
    (hsubIso : Subsingleton {v : ↥V // (zfSimpleGraph V E).neighborSet v = ∅}) :
    HasDistinguishingIndex M V E := by
  have hwoE := isZFWellOrderable_edges hM hVM hEM hG hwo
  let K : (ZFSet.{u} → ZFSet.{u} → Prop) → Prop := fun Rel ↦
    ∀ φ, IsZFAutomorphism M V E φ →
      (∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
        ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
        Rel ({u, v} : ZFSet.{u}) ({u', v'} : ZFSet.{u})) → φ = ZFClass.zfId V
  have hiff : ∀ C, IsZFDistinguishingEdgeColorable M V E C ↔
      ∃ f, C ∈ M ∧ f ∈ M ∧ ZFSet.IsFunc E C f ∧
        K (fun x₁ x₂ ↦ ∃ c, ZFSet.pair x₁ c ∈ f ∧ ZFSet.pair x₂ c ∈ f) := fun C ↦ by
    simp only [isZFDistinguishingEdgeColorable_iff, isZFDistinguishingEdgeColoring_iff, K]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hf ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦
        imp_congr_left (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
          forall₂_congr fun u' _ ↦ forall₂_congr fun v' _ ↦ imp_congr_right fun huvE ↦
          imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
    obtain ⟨c₀, huc₀, hun⟩ := hf.2 ({u, v} : ZFSet.{u}) huvE
    exact ⟨fun h ↦ ⟨c₀, huc₀, h c₀ huc₀⟩, fun ⟨c, huc, hvc⟩ c' huc' ↦
      (hun c' huc').trans (hun c huc).symm ▸ hvc⟩
  have hKid : K (· = ·) := fun φ hφ hpres ↦ by
    obtain ⟨_, iso, rfl⟩ := (isZFAutomorphism_iff_exists_iso hG).mp hφ; let G := zfSimpleGraph V E
    have hfixEdge : ∀ {x y : ↥V}, G.Adj x y →
        (x = iso x ∧ y = iso y) ∨ (x = iso y ∧ y = iso x) := fun {x y} hadj ↦
      (upair_eq_iff_local.mp (hpres x.1 x.2 y.1 y.2 (iso x).1 (iso x).2 (iso y).1 (iso y).2
        (zfSimpleGraph_adj.mp hadj).2 (mem_mapToZFFunc.mpr ⟨x, rfl⟩)
        (mem_mapToZFFunc.mpr ⟨y, rfl⟩))).imp
        (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
    have hfix2 : ∀ {x y₁ y₂ : ↥V}, G.Adj x y₁ → G.Adj x y₂ → y₁ ≠ y₂ → iso x = x :=
      fun h₁ h₂ hne ↦ (hfixEdge h₁).elim (·.1.symm) fun ⟨_, hx⟩ ↦
        (hfixEdge h₂).elim (·.1.symm) fun ⟨_, hx'⟩ ↦ (hne (hx.trans hx'.symm)).elim
    have hiso_id : ∀ x : ↥V, iso.toEquiv x = x := fun x ↦ by
      change iso x = x
      rcases (G.neighborSet x).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
      · have h0' : G.neighborSet (iso x) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
          Set.eq_empty_iff_forall_notMem.mp h0 _
            (iso.map_adj_iff.mp (show G.Adj (iso x) (iso (iso.symm w)) by simpa using hw))
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨iso x, h0'⟩ : {v : ↥V // G.neighborSet v = ∅}) ⟨x, h0⟩)
      · by_cases hex : ∃ z ∈ G.neighborSet x, z ≠ y
        · obtain ⟨z, hz, hzy⟩ := hex; exact hfix2 hz hy hzy
        · push Not at hex
          have hnx : G.neighborSet x = {y} := Set.ext fun z ↦
            ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hex z hz),
              fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hy⟩
          have hex_y : ∃ w ∈ G.neighborSet y, w ≠ x := by
            by_contra! hall
            have hny : G.neighborSet y = {x} := Set.ext fun w ↦
              ⟨fun hw ↦ Set.mem_singleton_iff.mpr (hall w hw),
                fun hw ↦ Set.mem_singleton_iff.mp hw ▸ hy.symm⟩
            exact hnoIsoEdge (SimpleGraph.hasIsolatedEdge_iff.mpr ⟨x, y, hy, hnx, hny⟩)
          obtain ⟨w, hw, hwx⟩ := hex_y
          exact (hfixEdge hy).elim (·.1.symm) fun ⟨hxy, _⟩ ↦
            (hy.ne (hxy.trans (hfix2 hw hy.symm hwx))).elim
    ext p; rw [mem_mapToZFFunc, mem_zfId_iff_local]
    exact ⟨fun ⟨x, hp⟩ ↦ ⟨x.1, x.2, hp.trans (congrArg (fun z : ↥V ↦ ZFSet.pair x.1 z.1)
        (hiso_id x))⟩,
      fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, hu⟩, hp.trans (congrArg (fun z : ↥V ↦ ZFSet.pair u z.1)
        (hiso_id ⟨u, hu⟩)).symm⟩⟩
  obtain ⟨C, hCM, hPC, hmin⟩ := exists_least_colorSet_of_kernel hM hEM hwoE (K := K) hKid
    (fun hcongr hK φ hφ hpres ↦ hK φ hφ fun u hu v hv u' hu' v' hv' huvE huu' hvv' ↦
      have hu'v'E := ((isZFAutomorphism_iff.mp hφ).2.2 u hu v hv u' hu' v' hv' huu' hvv').mp huvE
      (hcongr _ huvE _ hu'v'E).mpr (hpres u hu v hv u' hu' v' hv' huvE huu' hvv'))
  exact (hasDistinguishingIndex_iff_of_isZFModel hM).mpr
    ⟨C, hCM, (hiff C).mpr hPC, fun C' hC'M hC' ↦ hmin C' hC'M ((hiff C').mp hC')⟩

/-- Every infinite connected graph in `M` on a well-orderable vertex set has a distinguishing
index in `M`. -/
theorem wellOrderable_infinite_connected_hasDistinguishingIndex (hM : M.IsZFModel)
    (hVM : V ∈ M) (hEM : E ∈ M) (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V)
    (hinf : IsZFInfinite V) (hconn : IsZFConnected V E) : HasDistinguishingIndex M V E := by
  have : Infinite ↥V := isZFInfinite_iff.mp hinf
  have hc : (zfSimpleGraph V E).Connected := isZFConnected_iff.mp hconn
  have hnoIsoV : (zfSimpleGraph V E).HasNoIsolatedVertices :=
    SimpleGraph.hasNoIsolatedVertices_of_connected_nontrivial hc
  have hsubIso : Subsingleton {v : ↥V // (zfSimpleGraph V E).neighborSet v = ∅} :=
    ⟨fun ⟨v, hv⟩ _ ↦ by
      obtain ⟨w, hw⟩ :=
        (SimpleGraph.hasNoIsolatedVertices_iff_neighborSet_nonempty.mp hnoIsoV) v
      exact (Set.notMem_empty w (hv ▸ hw)).elim⟩
  have hnoIsoEdge : ¬ (zfSimpleGraph V E).HasIsolatedEdge := by
    rw [SimpleGraph.hasIsolatedEdge_iff]
    rintro ⟨u, v, _, hnu, hnv⟩
    have hclosed : ∀ {a b : ↥V}, (zfSimpleGraph V E).Walk a b →
        a ∈ ({u, v} : Set ↥V) → b ∈ ({u, v} : Set ↥V) := by
      intro a b p; induction p with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr (Set.mem_singleton_iff.mp (hnu ▸ hadj)))
        · exact ih (Or.inl (Set.mem_singleton_iff.mp (hnv ▸ hadj)))
    have hex_w : ∃ w : ↥V, w ∉ ({u, v} : Set ↥V) := by
      let emb := Infinite.natEmbedding ↥V; by_contra! hall
      have hm (n : ℕ) : emb n = u ∨ emb n = v := by simpa using hall (emb n)
      rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rcases hm 2 with h2 | h2 <;>
        first
        | exact absurd (emb.injective (h0.trans h1.symm)) (by decide)
        | exact absurd (emb.injective (h0.trans h2.symm)) (by decide)
        | exact absurd (emb.injective (h1.trans h2.symm)) (by decide)
    obtain ⟨w, hw⟩ := hex_w; obtain ⟨p⟩ := hc u w; exact hw (hclosed p (Or.inl rfl))
  exact wellOrderable_hasDistinguishingIndex hM hVM hEM hG hwo hnoIsoEdge hsubIso

/-! ### 4. Covering and Matching Properties on Well-Ordered Graphs -/

/-- Every graph in `M` on a well-orderable vertex set has a minimal vertex cover in `M`. -/
theorem wellOrderable_hasMinimalVertexCover (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : HasMinimalVertexCover M V E := by
  obtain ⟨ξ, hξM, heq⟩ := isZFWellOrderable_iff.mp hwo
  obtain ⟨w, hwM, hw⟩ := equipotent_iff.mp heq
  let htr := hM.isTransitiveClass
  let inInter (u g x : ZFSet.{u}) : Prop := ∀ w' ∈ u, ∀ y, ZFSet.pair w' y ∈ g → x ∈ y
  let remCovers (u g z : ZFSet.{u}) : Prop :=
    ∀ e ∈ E, ∃ a ∈ V, a ∈ e ∧ inInter u g a ∧ a ≠ z
  let P (u g z : ZFSet.{u}) : Prop := inInter u g z ∧ ¬ (ZFSet.pair u z ∈ w ∧ remCovers u g z)
  have hdefInInter : ∀ {n : ℕ} (ui gi xi : Fin n),
      ZFClass.IsDef M n fun xs ↦ inInter (xs ui).1 (xs gi).1 (xs xi).1 := fun ui gi xi ↦
    (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 ui.succ).imp
      (ZFClass.IsDef.all (((ZFClass.zfDef_pairMem.toIsDef hM).relabel ![1, 0, gi.succ.succ]).imp
        (ZFClass.IsDef.of_mem xi.succ.succ 0))))).congr fun xs ↦
      ⟨fun h (w' : M) hw' (y : M) hy ↦ h w'.1 hw' y.1 hy,
       fun h w' hw' y hy ↦ h ⟨w', htr.mem_of_mem (xs ui).2 hw'⟩ hw'
        ⟨y, ZFClass.pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs gi).2 hy)⟩ hy⟩
  have hdefRem : ZFClass.IsDef M 3 fun xs ↦ remCovers (xs 1).1 (xs 2).1 (xs 0).1 :=
    (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem_const 0 ⟨E, hEM⟩).imp
      (ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨V, hVM⟩).and
        ((ZFClass.IsDef.of_mem 0 1).and
          ((hdefInInter 3 4 0).and (ZFClass.IsDef.of_eq 0 2).not)))))).congr fun _ ↦
      ⟨fun h (e : M) he ↦ let ⟨a, haV, hae, haI, haz⟩ := h e.1 he
        ⟨⟨a, htr.mem_of_mem hVM haV⟩, haV, hae, haI, haz⟩,
       fun h e he ↦ let ⟨a, haV, hae, haI, haz⟩ := h ⟨e, htr.mem_of_mem hEM he⟩ he
        ⟨a.1, haV, hae, haI, haz⟩⟩
  have hdefP : ZFClass.IsDef M 3 fun xs ↦ P (xs 1).1 (xs 2).1 (xs 0).1 :=
    (hdefInInter 1 2 0).and ((ZFClass.isDef_pairMem_const hM ⟨w, hwM⟩ 1 0).and hdefRem).not
  obtain ⟨S, gOf, F, hFM, hS_eq, hgOf, _, hF_mem⟩ := exists_ord_subset_rec hM hVM hξM hdefP
  let I : Ordinal.{u} → ZFSet.{u} := fun α ↦ V.sep fun x ↦ ∀ β < α, x ∈ S β
  have hinInter_iff : ∀ α : Ordinal.{u}, ∀ x ∈ V,
      inInter α.toZFSet (gOf α) x ↔ x ∈ I α := fun α x hxV ↦ by
    simp only [inInter, I, ZFSet.mem_sep, hxV, true_and]
    refine ⟨fun h β hβα ↦ h β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα) (S β)
      ((hgOf α β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα) (S β)).mpr
        ⟨β, hβα, rfl, rfl⟩), fun h w' hw' y hwy ↦ ?_⟩
    obtain ⟨β, hβα, _, rfl⟩ := (hgOf α w' hw' y).mp hwy; exact h β hβα
  have hS_sub_I : ∀ α : Ordinal.{u}, S α ⊆ I α := fun α x hx ↦
    (hinInter_iff α x (ZFSet.mem_sep.mp (hS_eq α ▸ hx)).1).mp (ZFSet.mem_sep.mp (hS_eq α ▸ hx)).2.1
  have hI_succ : ∀ β : Ordinal.{u}, I (β + 1) = S β := fun β ↦ by
    ext x; simp only [I, ZFSet.mem_sep, Order.lt_add_one_iff]
    refine ⟨fun ⟨_, hall⟩ ↦ hall β le_rfl, fun hx ↦
      ⟨(ZFSet.mem_sep.mp (hS_eq β ▸ hx)).1, fun γ hγβ ↦ (lt_or_eq_of_le hγβ).elim
        ((ZFSet.mem_sep.mp (hS_sub_I β hx)).2 γ ·) (· ▸ hx)⟩⟩
  have hrem_iff : ∀ α : Ordinal.{u}, ∀ z ∈ V, remCovers α.toZFSet (gOf α) z ↔
      (zfSimpleGraph V E).IsVertexCover (toVertexSubset V (I α \ {z})) := fun α z _ ↦ by
    refine ⟨fun hrem x y hadj ↦ ?_, fun hvc e he ↦ ?_⟩
    · obtain ⟨a, haV, hae, haI, haz⟩ := hrem _ (zfSimpleGraph_adj.mp hadj).2
      have ha_mem : a ∈ I α \ {z} := ZFSet.mem_sdiff.mpr
        ⟨(hinInter_iff α a haV).mp haI, fun h ↦ haz (ZFSet.mem_singleton.mp h)⟩
      exact (ZFSet.mem_insert_iff.mp hae).elim (fun h ↦ .inl (mem_toVertexSubset.mpr (h ▸ ha_mem)))
        (fun h ↦ .inr (mem_toVertexSubset.mpr (ZFSet.mem_singleton.mp h ▸ ha_mem)))
    · obtain ⟨u, huV, v, hvV, hne, rfl⟩ := isZFGraph_iff.mp hG e he
      have hadj : (zfSimpleGraph V E).Adj ⟨u, huV⟩ ⟨v, hvV⟩ :=
        zfSimpleGraph_adj.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩
      rcases hvc hadj with h | h
      · obtain ⟨huI', huz⟩ := ZFSet.mem_sdiff.mp (mem_toVertexSubset.mp h)
        exact ⟨u, huV, ZFSet.mem_insert u {v}, (hinInter_iff α u huV).mpr huI',
          fun e ↦ huz (ZFSet.mem_singleton.mpr e)⟩
      · obtain ⟨hvI', hvz⟩ := ZFSet.mem_sdiff.mp (mem_toVertexSubset.mp h)
        exact ⟨v, hvV, ZFSet.mem_insert_of_mem u (ZFSet.mem_singleton.mpr rfl),
          (hinInter_iff α v hvV).mpr hvI', fun e ↦ hvz (ZFSet.mem_singleton.mpr e)⟩
  have hvc_I : ∀ α ≤ ξ, (zfSimpleGraph V E).IsVertexCover (toVertexSubset V (I α)) := by
    intro α; induction α using Ordinal.limitRecOn with
    | zero => intro _ x _ _; exact .inl (mem_toVertexSubset.mpr
        (ZFSet.mem_sep.mpr ⟨x.2, fun β hβ ↦ (not_lt_of_ge (zero_le (a := β)) hβ).elim⟩))
    | add_one β ih =>
      intro hβ1; have hβξ : β < ξ := (lt_add_one β).trans_le hβ1; rw [hI_succ β]
      obtain ⟨vβ, hvβw, hvβu⟩ := hw.1.2 β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβξ)
      have hvβV : vβ ∈ V := (ZFSet.pair_mem_prod.mp (hw.1.1 hvβw)).2
      by_cases hrem : remCovers β.toZFSet (gOf β) vβ
      · have heq : S β = I β \ {vβ} := by
          ext x; rw [hS_eq β, ZFSet.mem_sep, ZFSet.mem_sdiff, ZFSet.mem_singleton]
          exact ⟨fun ⟨hxV, hxI, hnot⟩ ↦ ⟨(hinInter_iff β x hxV).mp hxI,
              fun hxv ↦ hnot ⟨hxv ▸ hvβw, hxv ▸ hrem⟩⟩,
            fun ⟨hxI, hne⟩ ↦ ⟨(ZFSet.mem_sep.mp hxI).1,
              (hinInter_iff β x (ZFSet.mem_sep.mp hxI).1).mpr hxI, fun ⟨hxw, _⟩ ↦ hne (hvβu x hxw)⟩⟩
        exact heq ▸ (hrem_iff β vβ hvβV).mp hrem
      · have heq : S β = I β := by
          ext x; rw [hS_eq β, ZFSet.mem_sep]
          exact ⟨fun ⟨hxV, hxI, _⟩ ↦ (hinInter_iff β x hxV).mp hxI,
            fun hxI ↦ ⟨(ZFSet.mem_sep.mp hxI).1,
              (hinInter_iff β x (ZFSet.mem_sep.mp hxI).1).mpr hxI,
              fun ⟨hxw, hrx⟩ ↦ hrem (hvβu x hxw ▸ hrx)⟩⟩
        exact heq ▸ ih hβξ.le
    | limit η hη ih =>
      intro hηξ x y hadj; by_contra hnot; push Not at hnot; obtain ⟨hxI, hyI⟩ := hnot
      have hex_x : ∃ β₁ < η, x.1 ∉ S β₁ := by
        by_contra! hall; exact hxI (mem_toVertexSubset.mpr (ZFSet.mem_sep.mpr ⟨x.2, hall⟩))
      have hex_y : ∃ β₂ < η, y.1 ∉ S β₂ := by
        by_contra! hall; exact hyI (mem_toVertexSubset.mpr (ZFSet.mem_sep.mpr ⟨y.2, hall⟩))
      obtain ⟨β₁, hβ₁η, hxS⟩ := hex_x; obtain ⟨β₂, hβ₂η, hyS⟩ := hex_y
      have hβη : max β₁ β₂ < η := max_lt hβ₁η hβ₂η
      have hanti : ∀ {γ δ : Ordinal.{u}}, γ ≤ δ → S δ ⊆ S γ := fun hle _ hz ↦
        (lt_or_eq_of_le hle).elim ((ZFSet.mem_sep.mp (hS_sub_I _ hz)).2 _) (· ▸ hz)
      have hvc_succ := ih (max β₁ β₂ + 1) (hη.succ_lt hβη) ((hη.succ_lt hβη).le.trans hηξ)
      rw [hI_succ (max β₁ β₂)] at hvc_succ
      exact (hvc_succ hadj).elim
        (fun hxβ ↦ hxS (hanti (le_max_left β₁ β₂) (mem_toVertexSubset.mp hxβ)))
        (fun hyβ ↦ hyS (hanti (le_max_right β₁ β₂) (mem_toVertexSubset.mp hyβ)))
  let C := V.sep fun x ↦ ∀ a ∈ ξ.toZFSet, ∀ y, ZFSet.pair a y ∈ F → x ∈ y
  have hCM : C ∈ M := ((ZFClass.IsDef.all ((ZFClass.IsDef.of_mem_const 0 ⟨_, hξM⟩).imp
      (ZFClass.IsDef.all ((ZFClass.isDef_pairMem_const hM ⟨F, hFM⟩ 1 0).imp
        (ZFClass.IsDef.of_mem 2 0))))).congr fun _ ↦
      ⟨fun h (a : M) ha (y : M) hy ↦ h a.1 ha y.1 hy,
       fun h a ha y hy ↦ h ⟨a, htr.mem_of_mem hξM ha⟩ ha
        ⟨y, ZFClass.pair_right_mem_of_isTransitive htr (htr.mem_of_mem hFM hy)⟩ hy⟩).sep_mem
    htr hM.satisfiesComprehension hVM
  have hC_eq : C = I ξ := by
    ext x; simp only [C, I, ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨fun h β hβξ ↦ h β.toZFSet
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβξ) (S β) ((hF_mem _).mpr ⟨β, hβξ, rfl⟩),
      fun h a _ y hay ↦ ?_⟩
    obtain ⟨β, hβξ, hp⟩ := (hF_mem _).mp hay; exact (ZFSet.pair_injective hp).2 ▸ h β hβξ
  refine hasMinimalVertexCover_iff.mpr ⟨C, isZFMinimalVertexCover_iff.mpr
    ⟨isZFVertexCover_iff.mpr ⟨hCM, ZFSet.sep_subset, hC_eq ▸ hvc_I ξ le_rfl⟩,
      fun C' hC' hsub ↦ ZFSet.ext fun x ↦ ⟨fun hx ↦ hsub hx, fun hxC ↦ ?_⟩⟩⟩
  by_contra hxC'; obtain ⟨_, _, hC'vc⟩ := isZFVertexCover_iff.mp hC'
  have hxIξ : x ∈ I ξ := hC_eq ▸ hxC; have hxV : x ∈ V := (ZFSet.mem_sep.mp hxIξ).1
  obtain ⟨ax, hax, hwx⟩ := hw.2.2 x hxV; obtain ⟨α, hαξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hax
  have hC'_sub : toVertexSubset V C' ⊆ toVertexSubset V (I α \ {x}) := fun z hz ↦ by
    have hzC' := mem_toVertexSubset.mp hz; have hzIξ : z.1 ∈ I ξ := hC_eq ▸ hsub hzC'
    exact mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr ⟨ZFSet.mem_sep.mpr ⟨z.2, fun β hβα ↦
      (ZFSet.mem_sep.mp hzIξ).2 β (hβα.trans hαξ)⟩,
      fun hzx ↦ hxC' (ZFSet.mem_singleton.mp hzx ▸ hzC')⟩)
  have hxSα : x ∈ S α := (ZFSet.mem_sep.mp hxIξ).2 α hαξ; rw [hS_eq α, ZFSet.mem_sep] at hxSα
  exact hxSα.2.2 ⟨hwx, (hrem_iff α x hxV).mpr
    fun a b hadj ↦ (hC'vc hadj).imp (fun h ↦ hC'_sub h) (fun h ↦ hC'_sub h)⟩

/-- If `C` is a minimal vertex cover of `(V, E)` in `M`, then `V \ C` is a maximal independent
set of `(V, E)` in `M`. -/
theorem IsZFMinimalVertexCover.sdiff_isZFMaximalIndepSet (hM : M.IsZFModel) (hVM : V ∈ M)
    (hC : IsZFMinimalVertexCover M V E C) : IsZFMaximalIndepSet M V E (V \ C) := by
  obtain ⟨hCvc, hCmin⟩ := isZFMinimalVertexCover_iff.mp hC
  obtain ⟨hCM, _, hvc⟩ := isZFVertexCover_iff.mp hCvc; let hrud := hM.isRudimentaryClosed
  have hind : (zfSimpleGraph V E).IsIndepSet (toVertexSubset V (V \ C)) :=
    fun x hx y hy _ hadj ↦ (hvc hadj).elim
      (fun hxC ↦ (ZFSet.mem_sdiff.mp (mem_toVertexSubset.mp hx)).2 (mem_toVertexSubset.mp hxC))
      (fun hyC ↦ (ZFSet.mem_sdiff.mp (mem_toVertexSubset.mp hy)).2 (mem_toVertexSubset.mp hyC))
  refine isZFMaximalIndepSet_iff.mpr ⟨isZFIndepSet_iff.mpr
    ⟨hrud.sdiff_mem hVM hCM, fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1, hind⟩, fun D' hD' hsub ↦ ?_⟩
  obtain ⟨hD'M, hD'V, hD'ind⟩ := isZFIndepSet_iff.mp hD'
  have hC'sub : V \ D' ⊆ C := fun z hz ↦ by
    obtain ⟨hzV, hzD'⟩ := ZFSet.mem_sdiff.mp hz
    by_contra hzC; exact hzD' (hsub (ZFSet.mem_sdiff.mpr ⟨hzV, hzC⟩))
  have hC'vc : (zfSimpleGraph V E).IsVertexCover (toVertexSubset V (V \ D')) := fun x y hadj ↦ by
    by_contra hnot; push Not at hnot
    have hxD' : x ∈ toVertexSubset V D' := mem_toVertexSubset.mpr <| by
      by_contra h; exact hnot.1 (mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr ⟨x.2, h⟩))
    have hyD' : y ∈ toVertexSubset V D' := mem_toVertexSubset.mpr <| by
      by_contra h; exact hnot.2 (mem_toVertexSubset.mpr (ZFSet.mem_sdiff.mpr ⟨y.2, h⟩))
    exact hD'ind hxD' hyD' hadj.ne hadj
  have heq := hCmin (V \ D') (isZFVertexCover_iff.mpr
    ⟨hrud.sdiff_mem hVM hD'M, fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1, hC'vc⟩) hC'sub
  ext z; refine ⟨fun hz ↦ hsub hz, fun hzD' ↦ ZFSet.mem_sdiff.mpr ⟨hD'V hzD', fun hzC ↦ ?_⟩⟩
  exact (ZFSet.mem_sdiff.mp (heq.symm ▸ hzC)).2 hzD'

/-- Every maximal independent set of `(V, E)` in `M` is a minimal dominating set in `M`. -/
theorem IsZFMaximalIndepSet.isZFMinimalDominatingSet (hM : M.IsZFModel) (hVM : V ∈ M)
    (hD : IsZFMaximalIndepSet M V E D) : IsZFMinimalDominatingSet M V E D := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨hDM, hDV, hmax⟩ := (isZFMaximalIndepSet_iff_maximal htr hrud hVM).mp hD
  obtain ⟨hind, hmax'⟩ := maximal_iff.mp hmax
  have hdom : (zfSimpleGraph V E).IsDominatingSet (toVertexSubset V D) := by
    rw [SimpleGraph.isDominatingSet_iff]; intro u huD
    have hex : ∃ a ∈ insert u (toVertexSubset V D), ∃ b ∈ insert u (toVertexSubset V D),
        a ≠ b ∧ (zfSimpleGraph V E).Adj a b := by
      by_contra! hall
      exact huD (hmax' (fun a ha b hb hne ↦ hall a ha b hb hne)
        (Set.subset_insert u _) ▸ Set.mem_insert u _)
    obtain ⟨a, ha, b, hb, hne, hadj⟩ := hex
    rcases Set.mem_insert_iff.mp ha with rfl | haD <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbD
    · exact (hne rfl).elim
    · exact ⟨b, hbD, hadj⟩
    · exact ⟨a, haD, hadj.symm⟩
    · exact (hind haD hbD hne hadj).elim
  have hvc_compl : (zfSimpleGraph V E).IsVertexCover (toVertexSubset V D)ᶜ := fun x y hadj ↦ by
    by_contra hnot; push Not at hnot
    exact hind (Set.notMem_compl_iff.mp hnot.1) (Set.notMem_compl_iff.mp hnot.2) hadj.ne hadj
  exact (isZFMinimalDominatingSet_iff_isMinimalDominatingSet htr hrud).mpr
    ⟨hDM, hDV, hvc_compl.isMinimalDominatingSet_compl hdom⟩

/-- Every graph in `M` on a well-orderable vertex set has a minimal dominating set in `M`. -/
theorem wellOrderable_hasMinimalDominatingSet (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : HasMinimalDominatingSet M V E := by
  obtain ⟨C, hC⟩ := hasMinimalVertexCover_iff.mp
    (wellOrderable_hasMinimalVertexCover hM hVM hEM hG hwo)
  exact hasMinimalDominatingSet_iff.mpr
    ⟨V \ C, (hC.sdiff_isZFMaximalIndepSet hM hVM).isZFMinimalDominatingSet hM hVM⟩

/-- Every graph in `M` on a well-orderable vertex set has a maximal matching in `M`. -/
theorem wellOrderable_hasMaximalMatching (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V) : HasMaximalMatching M V E := by
  obtain ⟨η, hηM, heqE⟩ := isZFWellOrderable_iff.mp (isZFWellOrderable_edges hM hVM hEM hG hwo)
  obtain ⟨wE, hwEM, hwE⟩ := equipotent_iff.mp heqE; let htr := hM.isTransitiveClass
  let P (u g z : ZFSet.{u}) : Prop :=
    ZFSet.pair u z ∈ wE ∧ ∀ w' ∈ u, ∀ y, ZFSet.pair w' y ∈ g → ∀ e' ∈ y, ∀ v ∈ z, v ∉ e'
  have hdefP : ZFClass.IsDef M 3 fun xs ↦ P (xs 1).1 (xs 2).1 (xs 0).1 :=
    (ZFClass.isDef_pairMem_const hM ⟨wE, hwEM⟩ 1 0).and <|
      (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 2).imp
        (ZFClass.IsDef.all (((ZFClass.zfDef_pairMem.toIsDef hM).relabel ![1, 0, 4]).imp
          (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 1).imp
            (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 4).imp
              (ZFClass.IsDef.of_mem 0 1).not)))))))).congr fun xs ↦
        ⟨fun h (w' : M) hw' (y : M) hy (e' : M) he' (v : M) hv ↦ h w'.1 hw' y.1 hy e'.1 he' v.1 hv,
         fun h w' hw' y hy e' he' v hv ↦
          let hyM := ZFClass.pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 2).2 hy)
          h ⟨w', htr.mem_of_mem (xs 1).2 hw'⟩ hw' ⟨y, hyM⟩ hy
            ⟨e', htr.mem_of_mem hyM he'⟩ he' ⟨v, htr.mem_of_mem (xs 0).2 hv⟩ hv⟩
  obtain ⟨S, gOf, F, hFM, hS_eq, hgOf, _, hF_mem⟩ := exists_ord_subset_rec hM hEM hηM hdefP
  let M₀ := E.sep fun z ↦ ∃ a ∈ η.toZFSet, ∃ y, ZFSet.pair a y ∈ F ∧ z ∈ y
  have hM₀M : M₀ ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨_, hηM⟩).and
      (ZFClass.IsDef.ex ((ZFClass.isDef_pairMem_const hM ⟨F, hFM⟩ 1 0).and
        (ZFClass.IsDef.of_mem 2 0))))).congr fun _ ↦
      ⟨fun ⟨a, ha, y, h1, h2⟩ ↦ ⟨⟨a, htr.mem_of_mem hηM ha⟩, ha,
        ⟨y, ZFClass.pair_right_mem_of_isTransitive htr (htr.mem_of_mem hFM h1)⟩, h1, h2⟩,
       fun ⟨a, ha, y, h1, h2⟩ ↦ ⟨a.1, ha, y.1, h1, h2⟩⟩).sep_mem
    htr hM.satisfiesComprehension hEM
  have hmem_M₀ : ∀ {z}, z ∈ M₀ ↔ ∃ α < η, z ∈ S α := fun {z} ↦ by
    simp only [M₀, ZFSet.mem_sep]
    refine ⟨fun ⟨_, _, _, y, hay, hzy⟩ ↦ ?_, fun ⟨α, hαη, hzS⟩ ↦ ⟨(ZFSet.mem_sep.mp
      (hS_eq α ▸ hzS)).1, α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hαη, S α,
      (hF_mem _).mpr ⟨α, hαη, rfl⟩, hzS⟩⟩
    obtain ⟨α, hαη, hp⟩ := (hF_mem _).mp hay; exact ⟨α, hαη, (ZFSet.pair_injective hp).2 ▸ hzy⟩
  have hdisj_M₀ : ∀ {z₁ z₂ : ZFSet.{u}}, z₁ ∈ M₀ → z₂ ∈ M₀ → z₁ ≠ z₂ →
      ∀ v, ¬ (v ∈ z₁ ∧ v ∈ z₂) := by
    intro z₁ z₂ hz₁ hz₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨α₁, hα₁, hs₁⟩ := hmem_M₀.mp hz₁; obtain ⟨α₂, hα₂, hs₂⟩ := hmem_M₀.mp hz₂
    have hw₁ := (ZFSet.mem_sep.mp (hS_eq α₁ ▸ hs₁)).2.1
    have hw₂ := (ZFSet.mem_sep.mp (hS_eq α₂ ▸ hs₂)).2.1
    have hαne : α₁ ≠ α₂ := fun h ↦ hne ((hwE.1.2 _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₁)).unique hw₁ (h ▸ hw₂))
    rcases lt_or_gt_of_ne hαne with hlt | hgt
    · exact (ZFSet.mem_sep.mp (hS_eq α₂ ▸ hs₂)).2.2 α₁.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (S α₁)
        ((hgOf α₂ α₁.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (S α₁)).mpr
          ⟨α₁, hlt, rfl, rfl⟩) z₁ hs₁ v hv₂ hv₁
    · exact (ZFSet.mem_sep.mp (hS_eq α₁ ▸ hs₁)).2.2 α₂.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (S α₂)
        ((hgOf α₁ α₂.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (S α₂)).mpr
          ⟨α₂, hgt, rfl, rfl⟩) z₂ hs₂ v hv₁ hv₂
  have hmat : (zfSimpleGraph V E).IsMatchingSet (toEdgeSym2Set V M₀) := by
    rw [SimpleGraph.isMatchingSet_iff]
    refine ⟨fun s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    · obtain ⟨x, y, hne, rfl, hxy⟩ := mem_toEdgeSym2Set.mp hs
      exact zfSimpleGraph_adj.mpr ⟨hne, ZFSet.sep_subset hxy⟩
    · obtain ⟨a₁, b₁, _, rfl, hm₁⟩ := mem_toEdgeSym2Set.mp he₁
      obtain ⟨a₂, b₂, _, rfl, hm₂⟩ := mem_toEdgeSym2Set.mp he₂
      exact hdisj_M₀ hm₁ hm₂ (mt sym2_eq_iff_upair_eq.mpr hne) v.1
        ⟨mem_sym2_iff_mem_upair.mp hv₁, mem_sym2_iff_mem_upair.mp hv₂⟩
  have hmaxMat : (zfSimpleGraph V E).IsMaximalMatchingSet (toEdgeSym2Set V M₀) := by
    rw [SimpleGraph.isMaximalMatchingSet_iff]; refine ⟨hmat, fun x y hadj ↦ ?_⟩
    have heE : ({x.1, y.1} : ZFSet.{u}) ∈ E := (zfSimpleGraph_adj.mp hadj).2
    by_cases heM : ({x.1, y.1} : ZFSet.{u}) ∈ M₀
    · exact Or.inl ⟨s(x, y), mk_mem_toEdgeSym2Set_iff.mpr ⟨hadj.ne, heM⟩, Sym2.mem_mk_left x y⟩
    · obtain ⟨ae, hae, hwe⟩ := hwE.2.2 ({x.1, y.1} : ZFSet.{u}) heE
      obtain ⟨α, hαη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hae
      have hnotAll : ¬ ∀ w' ∈ α.toZFSet, ∀ yS, ZFSet.pair w' yS ∈ gOf α →
          ∀ e' ∈ yS, ∀ v ∈ ({x.1, y.1} : ZFSet.{u}), v ∉ e' := fun hall ↦
        heM (hmem_M₀.mpr ⟨α, hαη, hS_eq α ▸ ZFSet.mem_sep.mpr ⟨heE, hwe, hall⟩⟩)
      push Not at hnotAll; obtain ⟨w', hw'α, yS, hySg, e', he'y, v, hvxy, hve'⟩ := hnotAll
      obtain ⟨β, hβα, _, rfl⟩ := (hgOf α w' hw'α yS).mp hySg
      have he'M : e' ∈ M₀ := hmem_M₀.mpr ⟨β, hβα.trans hαη, he'y⟩
      rcases ZFSet.mem_insert_iff.mp hvxy with rfl | hv'
      · exact Or.inl (exists_mem_toEdgeSym2Set_of_mem_edge hG ZFSet.sep_subset he'M hve')
      · obtain rfl : v = y.1 := ZFSet.mem_singleton.mp hv'
        exact Or.inr (exists_mem_toEdgeSym2Set_of_mem_edge hG ZFSet.sep_subset he'M hve')
  exact hasMaximalMatching_iff.mpr ⟨M₀,
    (isZFMaximalMatching_iff_isMaximalMatchingSet htr hM.isRudimentaryClosed hG hEM).mpr
      ⟨hM₀M, ZFSet.sep_subset, hmaxMat⟩⟩

/-- Every graph in `M` on a well-orderable vertex set without isolated vertices admits a minimal
edge cover in `M`. -/
theorem wellOrderable_hasMinimalEdgeCover (hM : M.IsZFModel) (hVM : V ∈ M) (hEM : E ∈ M)
    (hG : IsZFGraph V E) (hwo : IsZFWellOrderable M V)
    (hnoIso : (zfSimpleGraph V E).HasNoIsolatedVertices) : HasMinimalEdgeCover M V E := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨η, hηM, heqE⟩ := isZFWellOrderable_iff.mp (isZFWellOrderable_edges hM hVM hEM hG hwo)
  obtain ⟨wE, hwEM, hwE⟩ := equipotent_iff.mp heqE
  obtain ⟨M₀, hM₀max⟩ := hasMaximalMatching_iff.mp
    (wellOrderable_hasMaximalMatching hM hVM hEM hG hwo)
  obtain ⟨hM₀M, hM₀E, hM₀matMax⟩ :=
    (isZFMaximalMatching_iff_isMaximalMatchingSet htr hrud hG hEM).mp hM₀max
  obtain ⟨hM₀mat, hM₀cov⟩ := SimpleGraph.isMaximalMatchingSet_iff.mp hM₀matMax
  let W := V.sep fun v ↦ ¬ ∃ e ∈ M₀, v ∈ e
  have hWM : W ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨M₀, hM₀M⟩).and
      (ZFClass.IsDef.of_mem 1 0))).not.congr fun _ ↦
      not_congr ⟨fun ⟨e, he, hv⟩ ↦ ⟨⟨e, htr.mem_of_mem hM₀M he⟩, he, hv⟩,
        fun ⟨e, he, hv⟩ ↦ ⟨e.1, he, hv⟩⟩).sep_mem htr hM.satisfiesComprehension hVM
  have hW_indep : ∀ {u v : ZFSet.{u}}, u ∈ W → v ∈ W → ({u, v} : ZFSet.{u}) ∉ E := by
    intro u v huW hvW huvE
    obtain ⟨huV, huN⟩ := ZFSet.mem_sep.mp huW; obtain ⟨hvV, hvN⟩ := ZFSet.mem_sep.mp hvW
    have hne : (⟨u, huV⟩ : ↥V) ≠ ⟨v, hvV⟩ := fun h ↦
      singleton_notMem_edges hG u ((show u = v from congrArg Subtype.val h) ▸ huvE)
    rcases hM₀cov (zfSimpleGraph_adj.mpr ⟨hne, huvE⟩) with ⟨s, hsM, hsu⟩ | ⟨s, hsM, hsv⟩
    · obtain ⟨a, b, _, rfl, habM⟩ := mem_toEdgeSym2Set.mp hsM
      exact huN ⟨{a.1, b.1}, habM, mem_sym2_iff_mem_upair.mp hsu⟩
    · obtain ⟨a, b, _, rfl, habM⟩ := mem_toEdgeSym2Set.mp hsM
      exact hvN ⟨{a.1, b.1}, habM, mem_sym2_iff_mem_upair.mp hsv⟩
  let isLeastInc (w e : ZFSet.{u}) : Prop := w ∈ e ∧ ∃ a ∈ η.toZFSet,
    ZFSet.pair a e ∈ wE ∧ ∀ b ∈ a, ∀ e' ∈ E, ZFSet.pair b e' ∈ wE → w ∉ e'
  let F := E.sep fun e ↦ ∃ w ∈ W, isLeastInc w e
  have hFM : F ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨W, hWM⟩).and
      ((ZFClass.IsDef.of_mem 0 1).and
        (ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨_, hηM⟩).and
          ((ZFClass.isDef_pairMem_const hM ⟨wE, hwEM⟩ 0 2).and
            (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem 0 1).imp
              (ZFClass.IsDef.all ((ZFClass.IsDef.of_mem_const 0 ⟨E, hEM⟩).imp
                ((ZFClass.isDef_pairMem_const hM ⟨wE, hwEM⟩ 1 0).imp
                  (ZFClass.IsDef.of_mem 3 0).not))))))))))).congr fun _ ↦
      ⟨fun ⟨w, hwW, hwe, a, ha, hae, hmin⟩ ↦
        ⟨⟨w, htr.mem_of_mem hWM hwW⟩, hwW, hwe, ⟨a, htr.mem_of_mem hηM ha⟩, ha, hae,
          fun (b : M) hb (e' : M) he' ↦ hmin b.1 hb e'.1 he'⟩,
       fun ⟨w, hwW, hwe, a, ha, hae, hmin⟩ ↦
        ⟨w.1, hwW, hwe, a.1, ha, hae, fun b hb e' he' ↦
          hmin ⟨b, htr.mem_of_mem a.2 hb⟩ hb ⟨e', htr.mem_of_mem hEM he'⟩ he'⟩⟩).sep_mem
    htr hM.satisfiesComprehension hEM
  have hex_F : ∀ w ∈ W, ∃! e, e ∈ E ∧ isLeastInc w e := fun w hwW ↦ by
    obtain ⟨y, hadj⟩ := (SimpleGraph.hasNoIsolatedVertices_iff_neighborSet_nonempty.mp hnoIso)
      ⟨w, ZFSet.sep_subset hwW⟩
    have he₀E : ({w, y.1} : ZFSet.{u}) ∈ E := (zfSimpleGraph_adj.mp hadj).2
    obtain ⟨a₀, ha₀, hwe₀⟩ := hwE.2.2 _ he₀E
    obtain ⟨α₀, hα₀η, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₀
    let IncOrd : Set Ordinal.{u} := {α | α < η ∧ ∃ e ∈ E, ZFSet.pair α.toZFSet e ∈ wE ∧ w ∈ e}
    let μ := sInf IncOrd
    obtain ⟨hμη, fw, hfwE, hμfw, hwfw⟩ : μ ∈ IncOrd :=
      csInf_mem ⟨α₀, hα₀η, _, he₀E, hwe₀, ZFSet.mem_insert w _⟩
    have hmin_μ : ∀ b ∈ μ.toZFSet, ∀ e' ∈ E, ZFSet.pair b e' ∈ wE → w ∉ e' := fun b hb e' he' hbE'
      hwe' ↦ let ⟨β, hβμ, hbEq⟩ := Ordinal.mem_toZFSet_iff.mp hb
      not_lt_of_ge (csInf_le' (s := IncOrd) ⟨hβμ.trans hμη, e', he', hbEq ▸ hbE', hwe'⟩) hβμ
    refine ⟨fw, ⟨hfwE, hwfw, μ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hμη, hμfw, hmin_μ⟩,
      fun e₂ ⟨he₂E, hwe₂, a₂, ha₂, ha₂e₂, hmin₂⟩ ↦ ?_⟩
    obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    have hβμ : β = μ := (lt_trichotomy β μ).elim
      (fun hlt ↦ (hmin_μ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) e₂ he₂E ha₂e₂ hwe₂).elim)
      (Or.elim · id fun hgt ↦
        (hmin₂ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) fw hfwE hμfw hwfw).elim)
    exact (hwE.1.2 _ ha₂).unique ha₂e₂ (hβμ ▸ hμfw)
  let M₁ := M₀.sep fun e ↦ ∃ u ∈ e, ¬ ∃ f ∈ F, u ∈ f
  have hM₁M : M₁ ∈ M := ((ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem 0 1).and
      (ZFClass.IsDef.ex ((ZFClass.IsDef.of_mem_const 0 ⟨F, hFM⟩).and
        (ZFClass.IsDef.of_mem 1 0))).not)).congr fun xs ↦
      ⟨fun ⟨u, hue, hnot⟩ ↦ ⟨⟨u, htr.mem_of_mem (xs 0).2 hue⟩, hue,
        fun ⟨f, hfF, huf⟩ ↦ hnot ⟨f.1, hfF, huf⟩⟩,
       fun ⟨u, hue, hnot⟩ ↦ ⟨u.1, hue,
        fun ⟨f, hfF, huf⟩ ↦ hnot ⟨⟨f, htr.mem_of_mem hFM hfF⟩, hfF, huf⟩⟩⟩).sep_mem
    htr hM.satisfiesComprehension hM₀M
  let C := F ∪ M₁
  have hCM : C ∈ M := hrud.union_mem hFM hM₁M
  have hCE : C ⊆ E := fun _ hz ↦ (ZFSet.mem_union.mp hz).elim
    (fun h ↦ ZFSet.sep_subset h) (fun h ↦ hM₀E (ZFSet.sep_subset h))
  have hpriv : ∀ e ∈ C, ∃ u ∈ V, u ∈ e ∧ ∀ e' ∈ C, u ∈ e' → e' = e := fun e heC ↦ by
    rcases ZFSet.mem_union.mp heC with heF | heM₁
    · obtain ⟨heE, w, hwW, hinc⟩ := ZFSet.mem_sep.mp heF
      refine ⟨w, ZFSet.sep_subset hwW, hinc.1, fun e' he'C hwe' ↦ ?_⟩
      rcases ZFSet.mem_union.mp he'C with he'F | he'M₁
      · obtain ⟨he'E, w', hw'W, hinc'⟩ := ZFSet.mem_sep.mp he'F
        obtain ⟨u₁, _, u₂, _, _, heq'⟩ := isZFGraph_iff.mp hG e' he'E
        have hww' : w = w' := by
          by_contra hne
          have hpair : e' = {w, w'} := by
            rcases ZFSet.mem_insert_iff.mp (heq' ▸ hwe') with rfl | h₁ <;>
              rcases ZFSet.mem_insert_iff.mp (heq' ▸ hinc'.1) with rfl | h₂
            · exact (hne rfl).elim
            · rw [ZFSet.mem_singleton.mp h₂]; exact heq'
            · rw [ZFSet.mem_singleton.mp h₁, upair_comm_local]; exact heq'
            · exact (hne ((ZFSet.mem_singleton.mp h₁).trans
                (ZFSet.mem_singleton.mp h₂).symm)).elim
          exact hW_indep hwW hw'W (hpair ▸ he'E)
        exact (hex_F w hwW).unique ⟨he'E, hww' ▸ hinc'⟩ ⟨heE, hinc⟩
      · exact ((ZFSet.mem_sep.mp hwW).2 ⟨e', ZFSet.sep_subset he'M₁, hwe'⟩).elim
    · obtain ⟨heM₀, u, hue, huNotF⟩ := ZFSet.mem_sep.mp heM₁
      have huV : u ∈ V := mem_verts_of_mem_edge hG (hM₀E heM₀) hue
      refine ⟨u, huV, hue, fun e' he'C hue' ↦ ?_⟩
      rcases ZFSet.mem_union.mp he'C with he'F | he'M₁
      · exact (huNotF ⟨e', he'F, hue'⟩).elim
      · have he'M₀ : e' ∈ M₀ := ZFSet.sep_subset he'M₁
        by_contra hne_e
        obtain ⟨x₁, hx₁, x₂, hx₂, hne₁, rfl⟩ := isZFGraph_iff.mp hG e (hM₀E heM₀)
        obtain ⟨y₁, hy₁, y₂, hy₂, hne₂, rfl⟩ := isZFGraph_iff.mp hG e' (hM₀E he'M₀)
        have hs₁ : s((⟨x₁, hx₁⟩ : ↥V), ⟨x₂, hx₂⟩) ∈ toEdgeSym2Set V M₀ :=
          mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ hne₁ (congrArg Subtype.val h), heM₀⟩
        have hs₂ : s((⟨y₁, hy₁⟩ : ↥V), ⟨y₂, hy₂⟩) ∈ toEdgeSym2Set V M₀ :=
          mk_mem_toEdgeSym2Set_iff.mpr ⟨fun h ↦ hne₂ (congrArg Subtype.val h), he'M₀⟩
        exact Set.disjoint_left.mp ((SimpleGraph.isMatchingSet_iff _ _).mp hM₀mat |>.2 hs₁ hs₂
            (mt sym2_eq_iff_upair_eq.mp (Ne.symm hne_e)))
          ((mem_sym2_iff_mem_upair (x := (⟨u, huV⟩ : ↥V))).mpr hue)
          ((mem_sym2_iff_mem_upair (x := (⟨u, huV⟩ : ↥V))).mpr hue')
  have hec : (zfSimpleGraph V E).IsEdgeCover (toEdgeSym2Set V C) := by
    rw [SimpleGraph.isEdgeCover_iff]
    refine ⟨fun s hs ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨x, y, hne, rfl, hxy⟩ := mem_toEdgeSym2Set.mp hs
      exact zfSimpleGraph_adj.mpr ⟨hne, hCE hxy⟩
    · by_cases hvW : v.1 ∈ W
      · obtain ⟨fw, ⟨hfwE, hinc⟩, _⟩ := hex_F v.1 hvW
        exact exists_mem_toEdgeSym2Set_of_mem_edge hG hCE
          (ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hfwE, v.1, hvW, hinc⟩))) hinc.1
      · have hexM₀ : ∃ e ∈ M₀, v.1 ∈ e := by
          by_contra hnot; exact hvW (ZFSet.mem_sep.mpr ⟨v.2, hnot⟩)
        obtain ⟨e, heM₀, hve⟩ := hexM₀
        by_cases hexF : ∃ f ∈ F, v.1 ∈ f
        · obtain ⟨f, hfF, hvf⟩ := hexF
          exact exists_mem_toEdgeSym2Set_of_mem_edge hG hCE (ZFSet.mem_union.mpr (.inl hfF)) hvf
        · exact exists_mem_toEdgeSym2Set_of_mem_edge hG hCE
            (ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨heM₀, v.1, hve, hexF⟩))) hve
  refine hasMinimalEdgeCover_iff.mpr ⟨C, isZFMinimalEdgeCover_iff.mpr
    ⟨isZFEdgeCover_iff.mpr ⟨hCM, hCE, hec⟩,
      fun C' hC' hsub ↦ ZFSet.ext fun e ↦ ⟨fun he ↦ hsub he, fun heC ↦ ?_⟩⟩⟩
  obtain ⟨u, huV, _, huniq⟩ := hpriv e heC
  obtain ⟨s, hsC', hus⟩ :=
    (SimpleGraph.isEdgeCover_iff _ _).mp (isZFEdgeCover_iff.mp hC').2.2 |>.2 ⟨u, huV⟩
  obtain ⟨a, b, _, rfl, habC'⟩ := mem_toEdgeSym2Set.mp hsC'
  exact huniq _ (hsub habC') (mem_sym2_iff_mem_upair.mp hus) ▸ habC'

end Papers.arxiv_2309_06116
