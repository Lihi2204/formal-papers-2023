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
public import Papers.arxiv_2309_06116.ProperColorings
import PaperLib.ModelTheory.Interpretation.HodgesGadgetGraph
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Section 4: Graph $H_1^1$, Distinguishing Colorings, and Theorem 4.2

Construction and graph properties of $H_1^1(\mathcal{A}, T)$, Claims 4.7–4.10, backward
implications `(6) ⇒ (1)` and `(7) ⇒ (1)`, and the complete 7-way equivalence of Theorem 4.2
from Section 4 of Amitayu Banerjee, Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing
colorings, proper colorings, and covering properties without the Axiom of Choice"*
(`arXiv:2309.06116`), proved in an arbitrary transitive $\mathsf{ZF}$ model under standard Lean
axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

variable {M : ZFClass.{u}} {U fam T T_fn C f V E : ZFSet.{u}} {k : ℕ}

/-! ### 0. Internal Definability and Choice-Free Helpers -/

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
    ZFClass.IsDef.ex_mem hM.isTransitiveClass ⟨A, hAM⟩ <|
    ZFClass.IsDef.ex_mem hM.isTransitiveClass ⟨B, hBM⟩ <|
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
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

private lemma mem_upair_iff {z a b : ZFSet.{u}} : z ∈ ({a, b} : ZFSet.{u}) ↔ z = a ∨ z = b := by
  rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private lemma mem_zfId_iff_local {A p : ZFSet.{u}} :
    p ∈ ZFClass.zfId A ↔ ∃ u ∈ A, p = ZFSet.pair u u :=
  ZFSet.mem_sep.trans ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨u, hu, hp⟩ ↦ ⟨hp ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hu⟩, u, hu, hp⟩⟩

private lemma aut_eq_zfId_of_fixes {φ : ZFSet.{u}} (hφ : IsZFAutomorphism M V E φ)
    (hfix : ∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ → u = v) : φ = ZFClass.zfId V := by
  obtain ⟨_, hφBij, _⟩ := isZFAutomorphism_iff.mp hφ
  ext p; rw [mem_zfId_iff_local]
  refine ⟨fun hp ↦ ?_, fun ⟨u, hu, hp⟩ ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, hpEq⟩ := ZFSet.mem_prod.mp (hφBij.1.1 hp)
    subst hpEq; exact ⟨u, hu, congrArg (ZFSet.pair u) (hfix u hu v hv hp).symm⟩
  · obtain ⟨v, huv, _⟩ := hφBij.1.2 u hu
    have hv : v ∈ V := (ZFSet.pair_mem_prod.mp (hφBij.1.1 huv)).2
    rw [← hfix u hu v hv huv] at huv; exact hp ▸ huv

/-! ### 1. Construction and Graph Properties of $H_1^1(\mathcal{A}, T)$ -/

/-- Tail vertex `t'` attached to `t_0` in $H_1^1(\mathcal{A}, T)$. -/
def h11Tp (fam T : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (g1Verts fam T) ∅

theorem h11Tp_def (fam T : ZFSet.{u}) :
    h11Tp fam T = ZFSet.pair (g1Verts fam T) ∅ := by rfl

theorem h11Tp_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M) :
    h11Tp fam T ∈ M :=
  hM.isRudimentaryClosed.pair_mem (g1Verts_mem hM hfamM hTM) hM.isRudimentaryClosed.empty_mem

theorem h11Tp_notMem_g1Verts (fam T : ZFSet.{u}) : h11Tp fam T ∉ g1Verts fam T :=
  pair_notMem_left (g1Verts fam T) ∅

/-- Endpoint tail vertex `t''` attached to `t'` in $H_1^1(\mathcal{A}, T)$. -/
def h11Tpp (fam T : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (g1Verts fam T) {∅}

theorem h11Tpp_def (fam T : ZFSet.{u}) :
    h11Tpp fam T = ZFSet.pair (g1Verts fam T) {∅} := by rfl

theorem h11Tpp_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M) :
    h11Tpp fam T ∈ M :=
  hM.isRudimentaryClosed.pair_mem (g1Verts_mem hM hfamM hTM)
    (hM.isRudimentaryClosed.singleton_mem hM.isRudimentaryClosed.empty_mem)

theorem h11Tpp_notMem_g1Verts (fam T : ZFSet.{u}) : h11Tpp fam T ∉ g1Verts fam T :=
  pair_notMem_left (g1Verts fam T) {∅}

theorem h11Tpp_ne_h11Tp (fam T : ZFSet.{u}) : h11Tpp fam T ≠ h11Tp fam T := fun h ↦
  ZFSet.notMem_empty ∅ ((ZFSet.ext_iff.mp (ZFSet.pair_injective h).2 ∅).mp
    (ZFSet.mem_singleton.mpr rfl))

/-- Vertex set `\{t'', t'\} \cup V_{G_1}` of $H_1^1(\mathcal{A}, T)$. -/
def h11Verts (fam T : ZFSet.{u}) : ZFSet.{u} :=
  insert (h11Tpp fam T) (insert (h11Tp fam T) (g1Verts fam T))

theorem h11Verts_def (fam T : ZFSet.{u}) :
    h11Verts fam T = insert (h11Tpp fam T) (insert (h11Tp fam T) (g1Verts fam T)) := by rfl

@[simp, grind =] theorem mem_h11Verts_iff {fam T v : ZFSet.{u}} :
    v ∈ h11Verts fam T ↔ v = h11Tpp fam T ∨ v = h11Tp fam T ∨ v ∈ g1Verts fam T := by
  rw [h11Verts_def, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff]

theorem h11Verts_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M) :
    h11Verts fam T ∈ M :=
  hM.isRudimentaryClosed.insert_mem (h11Tpp_mem hM hfamM hTM)
    (hM.isRudimentaryClosed.insert_mem (h11Tp_mem hM hfamM hTM) (g1Verts_mem hM hfamM hTM))

/-- Edge set of $H_1^1(\mathcal{A}, T)$, extending $H_1(\mathcal{A}, T)$ by `\{t'', t'\}` and
`\{t', t_0\}`. -/
def h11Edges (fam T T_fn : ZFSet.{u}) : ZFSet.{u} :=
  (h11Verts fam T ∪ zfRange T_fn).powerset.sep fun e ↦
    e ∈ h1Edges fam T_fn ∨
    e = ({h11Tpp fam T, h11Tp fam T} : ZFSet.{u}) ∨
    ∃ t₀ ∈ T, ZFSet.pair ∅ t₀ ∈ T_fn ∧ e = ({h11Tp fam T, t₀} : ZFSet.{u})

theorem h11Edges_def (fam T T_fn : ZFSet.{u}) : h11Edges fam T T_fn =
    (h11Verts fam T ∪ zfRange T_fn).powerset.sep fun e ↦
      e ∈ h1Edges fam T_fn ∨
      e = ({h11Tpp fam T, h11Tp fam T} : ZFSet.{u}) ∨
      ∃ t₀ ∈ T, ZFSet.pair ∅ t₀ ∈ T_fn ∧ e = ({h11Tp fam T, t₀} : ZFSet.{u}) := by rfl

@[simp, grind =] theorem mem_h11Edges_iff {fam T T_fn e : ZFSet.{u}} :
    e ∈ h11Edges fam T T_fn ↔
      e ∈ h1Edges fam T_fn ∨
      e = ({h11Tpp fam T, h11Tp fam T} : ZFSet.{u}) ∨
      ∃ t₀ ∈ T, ZFSet.pair ∅ t₀ ∈ T_fn ∧ e = ({h11Tp fam T, t₀} : ZFSet.{u}) := by
  rw [h11Edges_def, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨ZFSet.mem_powerset.mpr fun z hz ↦ ?_, h⟩⟩
  rcases h with he | rfl | ⟨t₀, ht₀, _, rfl⟩
  · rcases mem_h1Edges_iff.mp he with
        ⟨_, _, a, b, ha, hb, rfl⟩ | ⟨_, _, a, A, ha, hA, x, hx, rfl⟩
    · rcases mem_upair_iff.mp hz with rfl | rfl
      · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ha⟩))
      · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, hb⟩))
    · rcases mem_upair_iff.mp hz with rfl | rfl
      · exact ZFSet.mem_union.mpr (.inr (mem_zfRange.mpr ⟨_, ha⟩))
      · exact ZFSet.mem_union.mpr (.inl (mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
          (.inl (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨_, hA⟩, hx⟩)))))))
  · rcases mem_upair_iff.mp hz with rfl | rfl
    · exact ZFSet.mem_union.mpr (.inl (mem_h11Verts_iff.mpr (.inl rfl)))
    · exact ZFSet.mem_union.mpr (.inl (mem_h11Verts_iff.mpr (.inr (.inl rfl))))
  · rcases mem_upair_iff.mp hz with rfl | rfl
    · exact ZFSet.mem_union.mpr (.inl (mem_h11Verts_iff.mpr (.inr (.inl rfl))))
    · exact ZFSet.mem_union.mpr (.inl (mem_h11Verts_iff.mpr (.inr (.inr
        (mem_g1Verts_iff.mpr (.inr ht₀))))))

theorem h1Edges_subset_h11Edges : h1Edges fam T_fn ⊆ h11Edges fam T T_fn :=
  fun _ he ↦ mem_h11Edges_iff.mpr (.inl he)

theorem h11Edges_mem (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M) (hTFnM : T_fn ∈ M) :
    h11Edges fam T T_fn ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let V₁ := h11Verts fam T ∪ zfRange T_fn
  have hV₁M : V₁ ∈ M := hrud.union_mem (h11Verts_mem hM hfamM hTM) (zfRange_mem hM hTFnM)
  let P := V₁.powerset.sep (· ∈ M); have hPM : P ∈ M := hM.satisfiesPowerset V₁ hV₁M
  have hH₁M := h1Edges_mem hM hfamM hTFnM
  have hTpM := h11Tp_mem hM hfamM hTM
  have hEdge₀M := hrud.upair_mem (h11Tpp_mem hM hfamM hTM) hTpM
  have hEq : h11Edges fam T T_fn = P.sep fun e ↦
      e ∈ h1Edges fam T_fn ∨ e = ({h11Tpp fam T, h11Tp fam T} : ZFSet.{u}) ∨
      ∃ t₀ ∈ T, ZFSet.pair ∅ t₀ ∈ T_fn ∧ e = ({h11Tp fam T, t₀} : ZFSet.{u}) := by
    ext e; rw [h11Edges_def, ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_sep]
    refine ⟨fun ⟨hpow, he⟩ ↦ ⟨⟨hpow, ?_⟩, he⟩, fun ⟨⟨hpow, _⟩, he⟩ ↦ ⟨hpow, he⟩⟩
    rcases he with h1 | rfl | ⟨t₀, ht₀, _, rfl⟩
    · exact htr.mem_of_mem hH₁M h1
    · exact hEdge₀M
    · exact hrud.upair_mem hTpM (htr.mem_of_mem hTM ht₀)
  rw [hEq]
  refine sep_mem_of_isDef hM hPM <|
    (ZFClass.IsDef.of_mem_const 0 ⟨_, hH₁M⟩).or <|
    (ZFClass.IsDef.of_const_eq 0 ⟨_, hEdge₀M⟩).or <|
    ZFClass.IsDef.ex_mem htr ⟨T, hTM⟩ <|
      ((ZFClass.isDef_pairMem_const hM ⟨T_fn, hTFnM⟩ 0 1).fix ⟨∅, hrud.empty_mem⟩).and
      ((ZFClass.zfDef_isUpair.toIsDef hM).fix ⟨_, hTpM⟩)

theorem h11Graph_adj_iff {u v : ↥(h11Verts fam T)} :
    (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj u v ↔
      u ≠ v ∧ ({u.1, v.1} ∈ h1Edges fam T_fn ∨
        ({u.1, v.1} : ZFSet.{u}) = {h11Tpp fam T, h11Tp fam T} ∨
        ∃ t₀ ∈ T, ZFSet.pair ∅ t₀ ∈ T_fn ∧ ({u.1, v.1} : ZFSet.{u}) = {h11Tp fam T, t₀}) :=
  zfSimpleGraph_adj.trans (and_congr_right fun _ ↦ mem_h11Edges_iff)

theorem h11Graph_isZFGraph (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFGraph (h11Verts fam T) (h11Edges fam T T_fn) := by
  refine isZFGraph_iff.mpr fun e he ↦ ?_
  rcases mem_h11Edges_iff.mp he with he1 | rfl | ⟨t₀, ht₀, _, rfl⟩
  · obtain ⟨u, hu, v, hv, hne, heq⟩ := isZFGraph_iff.mp (h1Graph_isZFGraph hT hdisjT) e he1
    exact ⟨u, mem_h11Verts_iff.mpr (.inr (.inr hu)), v,
      mem_h11Verts_iff.mpr (.inr (.inr hv)), hne, heq⟩
  · exact ⟨h11Tpp fam T, mem_h11Verts_iff.mpr (.inl rfl), h11Tp fam T,
      mem_h11Verts_iff.mpr (.inr (.inl rfl)), h11Tpp_ne_h11Tp fam T, rfl⟩
  · exact ⟨h11Tp fam T, mem_h11Verts_iff.mpr (.inr (.inl rfl)), t₀,
      mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr (.inr ht₀)))),
      fun h ↦ h11Tp_notMem_g1Verts fam T (h ▸ mem_g1Verts_iff.mpr (.inr ht₀)), rfl⟩

theorem h11Graph_isZFInfinite (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn) :
    IsZFInfinite (h11Verts fam T) := by
  rw [isZFInfinite_iff]
  have _ : Infinite ↥(g1Verts fam T) := isZFInfinite_iff.mp (g1Graph_isZFInfinite hT)
  exact Infinite.of_injective
    (fun v : ↥(g1Verts fam T) ↦ (⟨v.1, mem_h11Verts_iff.mpr (.inr (.inr v.2))⟩ :
      ↥(h11Verts fam T))) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)

private def h11TppV (fam T : ZFSet.{u}) : ↥(h11Verts fam T) :=
  ⟨h11Tpp fam T, mem_h11Verts_iff.mpr (.inl rfl)⟩

private def h11TpV (fam T : ZFSet.{u}) : ↥(h11Verts fam T) :=
  ⟨h11Tp fam T, mem_h11Verts_iff.mpr (.inr (.inl rfl))⟩

private noncomputable def h11SpineV {T_fn : ZFSet.{u}}
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) (m : ℕ) : ↥(h11Verts fam T) :=
  ⟨(zfFuncToMap hT ⟨natZF m, natZF_mem_omega m⟩).1,
    mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
      (.inr (zfFuncToMap hT ⟨natZF m, natZF_mem_omega m⟩).2))))⟩

private noncomputable def h11SpinePrev {T_fn : ZFSet.{u}}
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) : ℕ → ↥(h11Verts fam T)
  | 0 => h11TpV fam T
  | k + 1 => h11SpineV hT k

private noncomputable def h11Block {U : ZFSet.{u}}
    (hfam : ZFSet.IsFunc ZFSet.omega U fam) (m : ℕ) : ZFSet.{u} :=
  Classical.choose (hfam.2 (natZF m) (natZF_mem_omega m))

private lemma h11TppV_val : (h11TppV fam T).1 = h11Tpp fam T := rfl
private lemma h11TpV_val : (h11TpV fam T).1 = h11Tp fam T := rfl
private lemma h11SpineV_mem_T {T_fn : ZFSet.{u}} (hT : ZFSet.IsFunc ZFSet.omega T T_fn) (m : ℕ) :
    (h11SpineV (fam := fam) hT m).1 ∈ T :=
  (zfFuncToMap hT ⟨natZF m, natZF_mem_omega m⟩).2
private lemma pair_mem_h11Block {U : ZFSet.{u}} (hfam : ZFSet.IsFunc ZFSet.omega U fam) (m : ℕ) :
    ZFSet.pair (natZF m) (h11Block hfam m) ∈ fam :=
  (Classical.choose_spec (hfam.2 (natZF m) (natZF_mem_omega m))).1
private lemma pair_mem_h11SpineV {T_fn : ZFSet.{u}}
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) (m : ℕ) :
    ZFSet.pair (natZF m) (h11SpineV (fam := fam) hT m).1 ∈ T_fn :=
  pair_zfFuncToMap_mem hT ⟨natZF m, natZF_mem_omega m⟩
private lemma h11SpineV_eq_of_pair {T_fn : ZFSet.{u}}
    (hT : ZFSet.IsFunc ZFSet.omega T T_fn) {m : ℕ} {t : ZFSet.{u}}
    (hmt : ZFSet.pair (natZF m) t ∈ T_fn) : (h11SpineV (fam := fam) hT m).1 = t :=
  (hT.2 (natZF m) (natZF_mem_omega m)).unique (pair_mem_h11SpineV hT m) hmt
private lemma h11SpineV_inj {T_fn : ZFSet.{u}}
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) {m n : ℕ}
    (h : (h11SpineV (fam := fam) hT.1 m).1 = (h11SpineV (fam := fam) hT.1 n).1) : m = n :=
  natZF_injective (hT.2.1 _ (natZF_mem_omega m) _ (natZF_mem_omega n) _
    (pair_mem_h11SpineV hT.1 m) (h ▸ pair_mem_h11SpineV hT.1 n))

private lemma h1Edges_elems_mem_g1Verts (hT : ZFSet.IsZFInjection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) {e z : ZFSet.{u}}
    (he : e ∈ h1Edges fam T_fn) (hz : z ∈ e) : z ∈ g1Verts fam T := by
  obtain ⟨a, ha, b, hb, _, rfl⟩ := isZFGraph_iff.mp (h1Graph_isZFGraph hT hdisjT) e he
  exact (mem_upair_iff.mp hz).elim (· ▸ ha) (· ▸ hb)

private lemma h11_adj_tpp_iff (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) (w : ↥(h11Verts fam T)) :
    (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj (h11TppV fam T) w ↔
      w = h11TpV fam T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h11Graph_adj_iff.mpr
    ⟨fun he ↦ h11Tpp_ne_h11Tp fam T (Subtype.ext_iff.mp he), .inr (.inl rfl)⟩⟩
  obtain ⟨_, he⟩ := h11Graph_adj_iff.mp h
  rcases he with h1 | heq | ⟨t₀, ht₀, _, heq⟩
  · have hm := h1Edges_elems_mem_g1Verts hT.isZFInjection hdisjT h1 (ZFSet.mem_insert _ _)
    rw [h11TppV_val] at hm; exact (h11Tpp_notMem_g1Verts fam T hm).elim
  · rcases upair_eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · rw [h11TppV_val] at h1; exact (h11Tpp_ne_h11Tp fam T h1).elim
  · rcases upair_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h11TppV_val] at h1; exact (h11Tpp_ne_h11Tp fam T h1).elim
    · rw [h11TppV_val] at h1
      exact (h11Tpp_notMem_g1Verts fam T (h1 ▸ mem_g1Verts_iff.mpr (.inr ht₀))).elim

private lemma h11_adj_tp_iff (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) (w : ↥(h11Verts fam T)) :
    (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj (h11TpV fam T) w ↔
      w = h11TppV fam T ∨ w = h11SpineV hT.1 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hw ↦ hw ▸ h11Graph_adj_iff.mpr
      ⟨fun he ↦ h11Tpp_ne_h11Tp fam T (Subtype.ext_iff.mp he).symm,
        .inr (.inl (upair_comm _ _))⟩)
    (fun hw ↦ hw ▸ h11Graph_adj_iff.mpr
      ⟨fun he ↦ h11Tp_notMem_g1Verts fam T (by
          rw [← h11TpV_val, Subtype.ext_iff.mp he]
          exact mem_g1Verts_iff.mpr (.inr (h11SpineV_mem_T hT.1 0))),
        .inr (.inr ⟨(h11SpineV hT.1 0).1, h11SpineV_mem_T hT.1 0,
          natZF_zero ▸ pair_mem_h11SpineV hT.1 0, rfl⟩)⟩)⟩
  obtain ⟨_, he⟩ := h11Graph_adj_iff.mp h
  rcases he with h1 | heq | ⟨t₀, ht₀, ht₀0, heq⟩
  · have hm := h1Edges_elems_mem_g1Verts hT.isZFInjection hdisjT h1 (ZFSet.mem_insert _ _)
    rw [h11TpV_val] at hm; exact (h11Tp_notMem_g1Verts fam T hm).elim
  · rcases upair_eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h11TpV_val] at h1; exact (h11Tpp_ne_h11Tp fam T h1.symm).elim
    · exact .inl (Subtype.ext h2)
  · rcases upair_eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [← natZF_zero] at ht₀0
      exact .inr (Subtype.ext (h2.trans (h11SpineV_eq_of_pair hT.1 ht₀0).symm))
    · rw [h11TpV_val] at h1
      exact (h11Tp_notMem_g1Verts fam T (h1 ▸ mem_g1Verts_iff.mpr (.inr ht₀))).elim

theorem h11Graph_isZFLocallyFinite (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFLocallyFinite (h11Verts fam T) (h11Edges fam T T_fn) := by
  classical
  rw [isZFLocallyFinite_iff]; intro v
  rcases mem_h11Verts_iff.mp v.2 with hv | hv | hv
  · have hv' : v = h11TppV fam T := Subtype.ext hv; subst hv'
    exact (Set.finite_singleton (h11TpV fam T)).subset fun w hw ↦
      (h11_adj_tpp_iff hT hdisjT w).mp hw
  · have hv' : v = h11TpV fam T := Subtype.ext hv; subst hv'
    refine ((Set.finite_singleton (h11TppV fam T)).insert (h11SpineV hT.1 0)).subset fun w hw ↦ ?_
    rcases (h11_adj_tp_iff hT hdisjT w).mp hw with h | h
    exacts [Set.mem_insert_of_mem _ h, Set.mem_insert_iff.mpr (.inl h)]
  · let S := (zfSimpleGraph (g1Verts fam T) (h1Edges fam T_fn)).neighborSet ⟨v.1, hv⟩
    have hS : S.Finite := isZFLocallyFinite_iff.mp
      (h1Graph_isZFLocallyFinite hfam hfin hdisj hT hdisjT) ⟨v.1, hv⟩
    let emb : ↥(g1Verts fam T) → ↥(h11Verts fam T) :=
      fun x ↦ ⟨x.1, mem_h11Verts_iff.mpr (.inr (.inr x.2))⟩
    refine ((hS.image emb).insert (h11TpV fam T)).subset fun w hw ↦ ?_
    obtain ⟨hne, he⟩ := h11Graph_adj_iff.mp hw
    rcases he with h1 | heq | ⟨_, _, _, heq⟩
    · have hw1 := h1Edges_elems_mem_g1Verts hT.isZFInjection hdisjT h1
        (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      exact Set.mem_insert_of_mem _ ⟨⟨w.1, hw1⟩, zfSimpleGraph_adj.mpr
        ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), h1⟩, Subtype.ext rfl⟩
    · exfalso
      rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert v.1 {w.1}) with h | h
      · exact h11Tpp_notMem_g1Verts fam T (h ▸ hv)
      · exact h11Tp_notMem_g1Verts fam T (h ▸ hv)
    · rcases upair_eq_iff.mp heq with ⟨hbad, _⟩ | ⟨_, h2⟩
      · exact (h11Tp_notMem_g1Verts fam T (hbad ▸ hv)).elim
      · exact Set.mem_insert_iff.mpr (.inl (Subtype.ext h2))

theorem h11Graph_isZFConnected (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    IsZFConnected (h11Verts fam T) (h11Edges fam T T_fn) := by
  let V := h11Verts fam T; let E := h11Edges fam T T_fn
  let V₁ := g1Verts fam T; let E₁ := h1Edges fam T_fn
  let incl : zfSimpleGraph V₁ E₁ →g zfSimpleGraph V E :=
    ⟨fun x ↦ ⟨x.1, mem_h11Verts_iff.mpr (.inr (.inr x.2))⟩,
      fun {x y} hadj ↦ zfSimpleGraph_adj.mpr ⟨fun h ↦ (zfSimpleGraph_adj.mp hadj).1
        (Subtype.ext (Subtype.mk.inj h)), h1Edges_subset_h11Edges
        (zfSimpleGraph_adj.mp hadj).2⟩⟩
  let t₀V₁ : ↥V₁ := ⟨(h11SpineV (fam := fam) hT.1 0).1,
    mem_g1Verts_iff.mpr (.inr (h11SpineV_mem_T hT.1 0))⟩
  have htp_t0 : (zfSimpleGraph V E).Adj (h11TpV fam T) (incl t₀V₁) := by
    change (zfSimpleGraph V E).Adj (h11TpV fam T) (h11SpineV hT.1 0)
    exact (h11_adj_tp_iff hT hdisjT _).mpr (.inr rfl)
  have hreach : ∀ v : ↥V, (zfSimpleGraph V E).Reachable (incl t₀V₁) v := fun v ↦ by
    rcases mem_h11Verts_iff.mp v.2 with hv | hv | hv
    · have hv' : v = h11TppV fam T := Subtype.ext hv; subst hv'
      exact htp_t0.symm.reachable.trans ((h11_adj_tpp_iff hT hdisjT _).mpr rfl).symm.reachable
    · have hv' : v = h11TpV fam T := Subtype.ext hv; subst hv'
      exact htp_t0.symm.reachable
    · obtain ⟨w⟩ := isZFConnected_iff.mp (h1Graph_isZFConnected hfam hT hdisjT) t₀V₁ ⟨v.1, hv⟩
      exact ⟨w.map incl⟩
  rw [isZFConnected_iff, SimpleGraph.connected_iff]
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨incl t₀V₁⟩⟩

/-! ### 2. First-Order Degree Formulas and Claim 4.7 (Spine Rigidity) -/

/-- First-order graph formula expressing that vertex `x₀` has exact degree `n`. -/
noncomputable def h11DegFormula (n : ℕ) : FirstOrder.Language.graph.Formula (Fin 1) :=
  FirstOrder.Language.graphHasExactNeighborsFormula n

theorem realize_h11DegFormula_iff {V : Type*} (Γ : SimpleGraph V) (n : ℕ) (x : Fin 1 → V) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V Γ.structure _
        (h11DegFormula n) x ↔
      (∃ u : Fin n → {w : V // Γ.Adj (x 0) w}, Function.Injective u) ∧
        ¬ ∃ u : Fin (n + 1) → {w : V // Γ.Adj (x 0) w}, Function.Injective u :=
  FirstOrder.Language.realize_graphHasExactNeighborsFormula_iff Γ n x

/-- First-order graph formula expressing that vertex `x₀` has degree `1` and a neighbor of
degree `2`. -/
noncomputable def h11PhiFormula : FirstOrder.Language.graph.Formula (Fin 1) :=
  FirstOrder.Language.graphHasExactNeighborsVar 1 0 ⊓
    FirstOrder.Language.Formula.iExs (Fin 1)
      (FirstOrder.Language.graphAdjVar (Sum.inl 0) (Sum.inr 0) ⊓
        FirstOrder.Language.graphHasExactNeighborsVar 2 (Sum.inr 0))

theorem realize_h11PhiFormula_iff {V : Type*} (Γ : SimpleGraph V) (x : Fin 1 → V) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V Γ.structure _
        h11PhiFormula x ↔
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V Γ.structure _
          (h11DegFormula 1) x ∧
        ∃ w : V, Γ.Adj (x 0) w ∧
          @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V Γ.structure _
            (h11DegFormula 2) ![w] := by
  let _ := Γ.structure
  rw [h11PhiFormula, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.realize_graphHasExactNeighborsVar,
    FirstOrder.Language.Formula.realize_iExs]
  simp only [FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.realize_graphAdjVar,
    FirstOrder.Language.realize_graphHasExactNeighborsVar,
    Sum.elim_inl, Sum.elim_inr]
  have hfun : ∀ a : V, (fun _ : Fin 1 ↦ a) = ![a] :=
    fun a ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  refine and_congr (by rw [hfun (x 0), show ![x 0] = x from funext fun i ↦ by
      rw [Fin.eq_zero i]; rfl]; rfl)
    ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, hw.1, by rw [← hfun (w 0)]; exact hw.2⟩,
      fun ⟨w, hw⟩ ↦ ⟨![w], hw.1, by dsimp; rw [hfun w]; exact hw.2⟩⟩

private lemma h11_adj_x_iff
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {m : ℕ} {A x : ZFSet.{u}} (hmA : ZFSet.pair (natZF m) A ∈ fam) (hx : x ∈ A)
    (hxV : x ∈ h11Verts fam T) (w : ↥(h11Verts fam T)) :
    (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj ⟨x, hxV⟩ w ↔
      w = h11SpineV hT.1 m := by
  have hxU : x ∈ (zfRange fam).sUnion :=
    ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨natZF m, hmA⟩, hx⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h11Graph_adj_iff.mpr
    ⟨fun he ↦ ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
        ⟨by rw [show x = (h11SpineV (fam := fam) hT.1 m).1 from Subtype.ext_iff.mp he]
            exact h11SpineV_mem_T hT.1 m, hxU⟩),
      .inl (mem_h1Edges_iff.mpr (.inr ⟨natZF m, natZF_mem_omega m,
        (h11SpineV hT.1 m).1, A, pair_mem_h11SpineV hT.1 m, hmA, x, hx, upair_comm _ _⟩))⟩⟩
  obtain ⟨_, he⟩ := h11Graph_adj_iff.mp h
  rcases he with h1 | heq | ⟨t₀, ht₀, _, heq⟩
  · rcases mem_h1Edges_iff.mp h1 with
        ⟨_, _, t₀, t₁, ht₀, ht₁, heq⟩ | ⟨n, hn, t₀, A', ht₀, hnA', x', hx', heq⟩
    · rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert x {w.1}) with rfl | rfl
      · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2, hxU⟩)).elim
      · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hT.1.1 ht₁)).2, hxU⟩)).elim
    · rcases upair_eq_iff.mp heq with ⟨hxt, _⟩ | ⟨rfl, h2⟩
      · exact (ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨by rw [show x = t₀ from hxt]; exact (ZFSet.pair_mem_prod.mp (hT.1.1 ht₀)).2,
            hxU⟩)).elim
      · have hnEq : n = natZF m := by
          by_contra hne
          exact ZFSet.notMem_empty x (hdisj n hn (natZF m) (natZF_mem_omega m) hne A' A hnA' hmA ▸
            ZFSet.mem_inter.mpr ⟨hx', hx⟩)
        subst hnEq; exact Subtype.ext (h2.trans (h11SpineV_eq_of_pair hT.1 ht₀).symm)
  · rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert x {w.1}) with hbad | hbad
    · exact (h11Tpp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inl hxU))).elim
    · exact (h11Tp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inl hxU))).elim
  · rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert x {w.1}) with hbad | hbad
    · exact (h11Tp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inl hxU))).elim
    · exact (ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr ⟨hbad ▸ ht₀, hxU⟩)).elim

private lemma h11_adj_spine_iff (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (m : ℕ) (w : ↥(h11Verts fam T)) :
    (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj (h11SpineV hT.1 m) w ↔
      w = h11SpinePrev hT.1 m ∨ w = h11SpineV hT.1 (m + 1) ∨ w.1 ∈ h11Block hfam m := by
  have htmT : (h11SpineV (fam := fam) hT.1 m).1 ∈ T := h11SpineV_mem_T hT.1 m
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, he⟩ := h11Graph_adj_iff.mp h
    rcases he with h1 | heq | ⟨t₀, _, ht₀0, heq⟩
    · rcases mem_h1Edges_iff.mp h1 with
          ⟨n, hn, t₀, t₁, ht₀, ht₁, heq⟩ | ⟨n, hn, t₀, A, ht₀, hnA, x, hx, heq⟩
      · obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp hn; rw [insert_natZF] at ht₁
        rcases upair_eq_iff.mp heq with ⟨hmt, hwt⟩ | ⟨hmt, hwt⟩
        · have hj : j = m := natZF_injective (hT.2.1 _ (natZF_mem_omega j) _
            (natZF_mem_omega m) _ ht₀ (hmt ▸ pair_mem_h11SpineV hT.1 m))
          subst hj
          exact .inr (.inl (Subtype.ext (hwt.trans (h11SpineV_eq_of_pair hT.1 ht₁).symm)))
        · have hj : j + 1 = m := natZF_injective (hT.2.1 _ (natZF_mem_omega (j + 1)) _
            (natZF_mem_omega m) _ ht₁ (hmt ▸ pair_mem_h11SpineV hT.1 m))
          cases m with
          | zero => omega
          | succ k =>
            have hjk : j = k := by omega
            subst hjk
            exact .inl (Subtype.ext (hwt.trans (h11SpineV_eq_of_pair hT.1 ht₀).symm))
      · rcases upair_eq_iff.mp heq with ⟨hmt, hwx⟩ | ⟨hmx, _⟩
        · have hnEq : n = natZF m := hT.2.1 n hn (natZF m) (natZF_mem_omega m) _ ht₀
            (hmt ▸ pair_mem_h11SpineV hT.1 m)
          have hAEq := (hfam.2 (natZF m) (natZF_mem_omega m)).unique (hnEq ▸ hnA)
            (pair_mem_h11Block hfam m)
          exact .inr (.inr (hwx ▸ hAEq ▸ hx))
        · exact (ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨htmT, hmx ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hx⟩⟩)).elim
    · rcases mem_upair_iff.mp (heq ▸ ZFSet.mem_insert (h11SpineV hT.1 m).1 {w.1}) with
          hbad | hbad
      · exact (h11Tpp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inr htmT))).elim
      · exact (h11Tp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inr htmT))).elim
    · rcases upair_eq_iff.mp heq with ⟨hbad, _⟩ | ⟨hmt, hwp⟩
      · exact (h11Tp_notMem_g1Verts fam T (hbad ▸ mem_g1Verts_iff.mpr (.inr htmT))).elim
      · have hm0 : m = 0 := natZF_injective (hT.2.1 _ (natZF_mem_omega m) _ (natZF_mem_omega 0) _
          (pair_mem_h11SpineV hT.1 m) (hmt ▸ natZF_zero.symm ▸ ht₀0))
        subst hm0; exact .inl (Subtype.ext hwp)
  · rcases h with rfl | rfl | hwA
    · cases m with
      | zero => exact ((h11_adj_tp_iff hT hdisjT (h11SpineV hT.1 0)).mpr (.inr rfl)).symm
      | succ k =>
        exact h11Graph_adj_iff.mpr ⟨fun he ↦ absurd (h11SpineV_inj hT (congrArg Subtype.val he))
            (by omega), .inl (mem_h1Edges_iff.mpr (.inl ⟨natZF k, natZF_mem_omega k,
            (h11SpineV hT.1 k).1, (h11SpineV hT.1 (k + 1)).1, pair_mem_h11SpineV hT.1 k,
            insert_natZF k ▸ pair_mem_h11SpineV hT.1 (k + 1), upair_comm _ _⟩))⟩
    · exact h11Graph_adj_iff.mpr ⟨fun he ↦ absurd (h11SpineV_inj hT (congrArg Subtype.val he))
          (by omega), .inl (mem_h1Edges_iff.mpr (.inl ⟨natZF m, natZF_mem_omega m,
          (h11SpineV hT.1 m).1, (h11SpineV hT.1 (m + 1)).1, pair_mem_h11SpineV hT.1 m,
          insert_natZF m ▸ pair_mem_h11SpineV hT.1 (m + 1), rfl⟩))⟩
    · have hwU : w.1 ∈ (zfRange fam).sUnion :=
        ZFSet.mem_sUnion.mpr ⟨h11Block hfam m, mem_zfRange.mpr ⟨_, pair_mem_h11Block hfam m⟩, hwA⟩
      exact h11Graph_adj_iff.mpr ⟨fun he ↦ ZFSet.notMem_empty _ (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨htmT, (congrArg Subtype.val he) ▸ hwU⟩),
        .inl (mem_h1Edges_iff.mpr (.inr ⟨natZF m, natZF_mem_omega m, (h11SpineV hT.1 m).1,
          h11Block hfam m, pair_mem_h11SpineV hT.1 m, pair_mem_h11Block hfam m, w.1, hwA, rfl⟩))⟩

private lemma deg1_of_unique_neighbor {V : Type*} {Γ : SimpleGraph V} {v w : V}
    (h : ∀ u, Γ.Adj v u ↔ u = w) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph V Γ.structure _
      (h11DegFormula 1) ![v] := by
  rw [realize_h11DegFormula_iff]
  refine ⟨⟨fun _ ↦ ⟨w, (h w).mpr rfl⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  exact absurd (hu (Subtype.ext (((h (u 0).1).mp (u 0).2).trans
    ((h (u 1).1).mp (u 1).2).symm))) (by decide)

private lemma h11_realize_deg1_tpp (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph _
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).structure _
        (h11DegFormula 1) ![h11TppV fam T] :=
  deg1_of_unique_neighbor (h11_adj_tpp_iff hT hdisjT)

private lemma h11_realize_deg2_tp (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn)
    (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph _
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).structure _
        (h11DegFormula 2) ![h11TpV fam T] := by
  rw [realize_h11DegFormula_iff]
  let u : Fin 2 → {w // (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj
      (h11TpV fam T) w} :=
    ![⟨h11TppV fam T, (h11_adj_tp_iff hT hdisjT _).mpr (.inl rfl)⟩,
      ⟨h11SpineV hT.1 0, (h11_adj_tp_iff hT hdisjT _).mpr (.inr rfl)⟩]
  have hne : (h11TppV fam T).1 ≠ (h11SpineV (fam := fam) hT.1 0).1 := fun h ↦ by
    rw [h11TppV_val] at h
    exact h11Tpp_notMem_g1Verts fam T (h ▸ mem_g1Verts_iff.mpr (.inr (h11SpineV_mem_T hT.1 0)))
  refine ⟨⟨u, fun i j h ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [u] at h
    all_goals first | rfl | exact absurd (congrArg (fun x ↦ x.1.1) h) hne |
      exact absurd (congrArg (fun x ↦ x.1.1) h).symm hne
  · have hc : ∀ i : Fin 3, (v i).1 = h11TppV fam T ∨ (v i).1 = h11SpineV hT.1 0 :=
      fun i ↦ (h11_adj_tp_iff hT hdisjT _).mp (v i).2
    rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2
    all_goals first
      | exact absurd (hv (Subtype.ext (h0.trans h1.symm))) (by decide)
      | exact absurd (hv (Subtype.ext (h0.trans h2.symm))) (by decide)
      | exact absurd (hv (Subtype.ext (h1.trans h2.symm))) (by decide)

private lemma h11_realize_deg1_mem_sUnion (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {x : ZFSet.{u}} (hxU : x ∈ (zfRange fam).sUnion) (hxV : x ∈ h11Verts fam T) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph _
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).structure _
        (h11DegFormula 1) ![⟨x, hxV⟩] := by
  obtain ⟨A, hAR, hxA⟩ := ZFSet.mem_sUnion.mp hxU
  obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
  obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
  exact deg1_of_unique_neighbor (h11_adj_x_iff hdisj hT hdisjT hnA hxA hxV)

private lemma h11_spine_has_three_neighbors (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (m : ℕ) :
    ∃ u : Fin 3 → {w : ↥(h11Verts fam T) //
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj (h11SpineV hT.1 m) w},
      Function.Injective u := by
  obtain ⟨x, hx⟩ := (ZFSet.eq_empty_or_nonempty (h11Block hfam m)).resolve_left
    (hne (natZF m) (natZF_mem_omega m) _ (pair_mem_h11Block hfam m))
  have hxU : x ∈ (zfRange fam).sUnion :=
    ZFSet.mem_sUnion.mpr ⟨h11Block hfam m, mem_zfRange.mpr ⟨_, pair_mem_h11Block hfam m⟩, hx⟩
  let xV : ↥(h11Verts fam T) := ⟨x, mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
    (.inl hxU))))⟩
  let u : Fin 3 → {w // (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).Adj
      (h11SpineV hT.1 m) w} :=
    ![⟨h11SpinePrev hT.1 m, (h11_adj_spine_iff hfam hT hdisjT m _).mpr (.inl rfl)⟩,
      ⟨h11SpineV hT.1 (m + 1), (h11_adj_spine_iff hfam hT hdisjT m _).mpr (.inr (.inl rfl))⟩,
      ⟨xV, (h11_adj_spine_iff hfam hT hdisjT m _).mpr (.inr (.inr hx))⟩]
  refine ⟨u, fun i j hij ↦ ?_⟩
  have h01 : (h11SpinePrev (fam := fam) hT.1 m).1 ≠ (h11SpineV (fam := fam) hT.1 (m + 1)).1 := by
    cases m with
    | zero =>
      change h11Tp fam T ≠ _
      exact fun h ↦ h11Tp_notMem_g1Verts fam T (h ▸ mem_g1Verts_iff.mpr
        (.inr (h11SpineV_mem_T hT.1 1)))
    | succ k => exact fun h ↦ absurd (h11SpineV_inj hT h) (by omega)
  have h02 : (h11SpinePrev (fam := fam) hT.1 m).1 ≠ x := by
    cases m with
    | zero =>
      change h11Tp fam T ≠ x
      exact fun h ↦ h11Tp_notMem_g1Verts fam T (h ▸ mem_g1Verts_iff.mpr (.inl hxU))
    | succ k => exact fun h ↦ ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
        ⟨h ▸ h11SpineV_mem_T hT.1 k, hxU⟩)
  have h12 : (h11SpineV (fam := fam) hT.1 (m + 1)).1 ≠ x := fun h ↦
    ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr ⟨h ▸ h11SpineV_mem_T hT.1 (m + 1), hxU⟩)
  fin_cases i <;> fin_cases j <;> dsimp only [u] at hij
  all_goals first
    | rfl | exact absurd (congrArg (fun z ↦ z.1.1) hij) h01
    | exact absurd (congrArg (fun z ↦ z.1.1) hij).symm h01
    | exact absurd (congrArg (fun z ↦ z.1.1) hij) h02
    | exact absurd (congrArg (fun z ↦ z.1.1) hij).symm h02
    | exact absurd (congrArg (fun z ↦ z.1.1) hij) h12
    | exact absurd (congrArg (fun z ↦ z.1.1) hij).symm h12

private lemma h11_realize_deg2_iff (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (v : ↥(h11Verts fam T)) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph _
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).structure _
        (h11DegFormula 2) ![v] ↔ v = h11TpV fam T := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h11_realize_deg2_tp hT hdisjT⟩
  rcases mem_h11Verts_iff.mp v.2 with hv0 | hv0 | hv0
  · have hv' : v = h11TppV fam T := Subtype.ext hv0; subst hv'
    obtain ⟨_, hnot⟩ := (realize_h11DegFormula_iff _ 1 ![h11TppV fam T]).mp
      (h11_realize_deg1_tpp hT hdisjT)
    exact (hnot ((realize_h11DegFormula_iff _ 2 ![h11TppV fam T]).mp hv).1).elim
  · exact Subtype.ext hv0
  · rcases mem_g1Verts_iff.mp hv0 with hvU | hvT
    · obtain ⟨_, hnot⟩ := (realize_h11DegFormula_iff _ 1 ![v]).mp
        (h11_realize_deg1_mem_sUnion hfam hdisj hT hdisjT hvU v.2)
      exact (hnot ((realize_h11DegFormula_iff _ 2 ![v]).mp hv).1).elim
    · obtain ⟨i, hi, hiv⟩ := hT.2.2 v.1 hvT
      obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hi
      have hvm : v = h11SpineV hT.1 m := Subtype.ext (h11SpineV_eq_of_pair hT.1 hiv).symm
      subst hvm
      exact (((realize_h11DegFormula_iff _ 2 ![h11SpineV hT.1 m]).mp hv).2
        (h11_spine_has_three_neighbors hfam hne hT hdisjT m)).elim

private lemma h11_realize_phi_iff (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (v : ↥(h11Verts fam T)) :
    @FirstOrder.Language.Formula.Realize FirstOrder.Language.graph _
        (zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)).structure _
        h11PhiFormula ![v] ↔ v = h11TppV fam T := by
  rw [realize_h11PhiFormula_iff]
  refine ⟨fun ⟨hv1, w, hvw, hw2⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨h11_realize_deg1_tpp hT hdisjT,
    h11TpV fam T, (h11_adj_tpp_iff hT hdisjT _).mpr rfl, h11_realize_deg2_tp hT hdisjT⟩⟩
  have hwt : w = h11TpV fam T := (h11_realize_deg2_iff hfam hne hdisj hT hdisjT w).mp hw2
  subst hwt
  rcases (h11_adj_tp_iff hT hdisjT v).mp hvw.symm with rfl | rfl
  · rfl
  · obtain ⟨u, hu⟩ := h11_spine_has_three_neighbors hfam hne hT hdisjT 0
    exact (((realize_h11DegFormula_iff _ 1 ![h11SpineV hT.1 0]).mp hv1).2
      ⟨u ∘ Fin.castSucc, hu.comp (Fin.castSucc_injective 2)⟩).elim

private lemma h11_iso_fixes_spine (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    (e : zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn) ≃g
      zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)) :
    e (h11TppV fam T) = h11TppV fam T ∧ e (h11TpV fam T) = h11TpV fam T ∧
      ∀ m : ℕ, e (h11SpineV hT.1 m) = h11SpineV hT.1 m := by
  let Γ := zfSimpleGraph (h11Verts fam T) (h11Edges fam T T_fn)
  have htpp : e (h11TppV fam T) = h11TppV fam T := by
    have h := (realize_graph_formula_iff_of_iso e h11PhiFormula ![h11TppV fam T]).mp
      ((h11_realize_phi_iff hfam hne hdisj hT hdisjT _).mpr rfl)
    rw [show e ∘ ![h11TppV fam T] = ![e (h11TppV fam T)] from
      funext fun i ↦ Subsingleton.elim i 0 ▸ rfl] at h
    exact (h11_realize_phi_iff hfam hne hdisj hT hdisjT _).mp h
  have htp : e (h11TpV fam T) = h11TpV fam T := by
    have h := (realize_graph_formula_iff_of_iso e (h11DegFormula 2) ![h11TpV fam T]).mp
      (h11_realize_deg2_tp hT hdisjT)
    rw [show e ∘ ![h11TpV fam T] = ![e (h11TpV fam T)] from
      funext fun i ↦ Subsingleton.elim i 0 ▸ rfl] at h
    exact (h11_realize_deg2_iff hfam hne hdisj hT hdisjT _).mp h
  have hspine : ∀ m : ℕ, e (h11SpineV (fam := fam) hT.1 m) = h11SpineV hT.1 m ∧
      e (h11SpinePrev (fam := fam) hT.1 m) = h11SpinePrev hT.1 m := fun m ↦ by
    induction m with
    | zero =>
      have hadj : Γ.Adj (h11TpV fam T) (e (h11SpineV hT.1 0)) := by
        rw [← htp]; exact e.map_adj_iff.mpr ((h11_adj_tp_iff hT hdisjT _).mpr (.inr rfl))
      rcases (h11_adj_tp_iff hT hdisjT _).mp hadj with hbad | heq
      · have hne0 : h11SpineV (fam := fam) hT.1 0 ≠ h11TppV fam T := fun he ↦
          h11Tpp_notMem_g1Verts fam T (by
            rw [← h11TppV_val, ← congrArg Subtype.val he]
            exact mem_g1Verts_iff.mpr (.inr (h11SpineV_mem_T hT.1 0)))
        exact (hne0 (e.injective (hbad.trans htpp.symm))).elim
      · exact ⟨heq, htp⟩
    | succ k ih =>
      have hadj : Γ.Adj (h11SpineV hT.1 k) (e (h11SpineV hT.1 (k + 1))) := by
        rw [← ih.1]
        exact e.map_adj_iff.mpr ((h11_adj_spine_iff hfam hT hdisjT k _).mpr (.inr (.inl rfl)))
      rcases (h11_adj_spine_iff hfam hT hdisjT k _).mp hadj with hbad | heq | hmemA
      · have hnek : h11SpineV (fam := fam) hT.1 (k + 1) ≠ h11SpinePrev hT.1 k := fun he ↦ by
          cases k with
          | zero =>
            exact h11Tp_notMem_g1Verts fam T (by
              rw [← h11TpV_val, show (h11TpV fam T).1 = (h11SpinePrev (fam := fam) hT.1 0).1 from
                rfl, ← congrArg Subtype.val he]
              exact mem_g1Verts_iff.mpr (.inr (h11SpineV_mem_T hT.1 1)))
          | succ k' => exact absurd (h11SpineV_inj hT (congrArg Subtype.val he)) (by omega)
        exact (hnek (e.injective (hbad.trans ih.2.symm))).elim
      · exact ⟨heq, ih.1⟩
      · exfalso
        have hxU : (e (h11SpineV hT.1 (k + 1))).1 ∈ (zfRange fam).sUnion :=
          ZFSet.mem_sUnion.mpr ⟨h11Block hfam k, mem_zfRange.mpr ⟨_, pair_mem_h11Block hfam k⟩,
            hmemA⟩
        have h1 := (realize_graph_formula_iff_of_iso e (h11DegFormula 1)
          ![h11SpineV hT.1 (k + 1)]).mpr (by
          rw [show e ∘ ![h11SpineV hT.1 (k + 1)] = ![e (h11SpineV hT.1 (k + 1))] from
            funext fun i ↦ Subsingleton.elim i 0 ▸ rfl]
          exact h11_realize_deg1_mem_sUnion hfam hdisj hT hdisjT hxU _)
        obtain ⟨u, hu⟩ := h11_spine_has_three_neighbors hfam hne hT hdisjT (k + 1)
        exact ((realize_h11DegFormula_iff _ 1 _).mp h1).2 ⟨u ∘ Fin.castSucc,
          hu.comp (Fin.castSucc_injective 2)⟩
  exact ⟨htpp, htp, fun m ↦ (hspine m).1⟩

/-- **Claim 4.7**: Every automorphism of $H_1^1(\mathcal{A}, T)$ fixes `t''`, `t'`, and `t_m` for
every `m ∈ ω`. -/
theorem h11_aut_fixes_spine (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {φ : ZFSet.{u}} (hφ : IsZFAutomorphism M (h11Verts fam T) (h11Edges fam T T_fn) φ) :
    ZFSet.pair (h11Tpp fam T) (h11Tpp fam T) ∈ φ ∧
      ZFSet.pair (h11Tp fam T) (h11Tp fam T) ∈ φ ∧
      ∀ n ∈ ZFSet.omega, ∀ t, ZFSet.pair n t ∈ T_fn → ZFSet.pair t t ∈ φ := by
  obtain ⟨_, e, rfl⟩ :=
    (isZFAutomorphism_iff_exists_iso (h11Graph_isZFGraph hT.isZFInjection hdisjT)).mp hφ
  obtain ⟨htpp, htp, hspine⟩ := h11_iso_fixes_spine hfam hne hdisj hT hdisjT e
  refine ⟨mem_mapToZFFunc.mpr ⟨h11TppV fam T, congrArg (ZFSet.pair _)
        (show h11Tpp fam T = (e.toEquiv (h11TppV fam T)).1 from
          (congrArg Subtype.val htpp).symm)⟩,
    mem_mapToZFFunc.mpr ⟨h11TpV fam T, congrArg (ZFSet.pair _)
        (show h11Tp fam T = (e.toEquiv (h11TpV fam T)).1 from (congrArg Subtype.val htp).symm)⟩,
    fun n hn t hnt ↦ ?_⟩
  obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn
  have hteq : (h11SpineV (fam := fam) hT.1 m).1 = t := h11SpineV_eq_of_pair hT.1 hnt
  exact mem_mapToZFFunc.mpr ⟨h11SpineV hT.1 m, congrArg₂ ZFSet.pair hteq.symm
    (show t = (e.toEquiv (h11SpineV hT.1 m)).1 from (congrArg Subtype.val (hspine m)).trans hteq
      |>.symm)⟩

/-! ### 3. Swap Automorphisms and Claim 4.8 (Orbit Characterization) -/

private lemma h11_swap_aut (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {n A x y : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hnA : ZFSet.pair n A ∈ fam)
    (hx : x ∈ A) (hy : y ∈ A) :
    ∃ φ, IsZFAutomorphism M (h11Verts fam T) (h11Edges fam T T_fn) φ ∧
      ZFSet.pair x y ∈ φ ∧ ZFSet.pair y x ∈ φ ∧
      ∀ z ∈ h11Verts fam T, z ≠ x → z ≠ y → ZFSet.pair z z ∈ φ := by
  classical
  let htr := hM.isTransitiveClass
  let V := h11Verts fam T; let E := h11Edges fam T T_fn
  have hVM : V ∈ M := h11Verts_mem hM hfamM hTM
  have hAR : A ∈ zfRange fam := mem_zfRange.mpr ⟨n, hnA⟩
  have hAM : A ∈ M := htr.mem_of_mem (zfRange_mem hM hfamM) hAR
  have hxM := htr.mem_of_mem hAM hx; have hyM := htr.mem_of_mem hAM hy
  have hxV : x ∈ V := mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
    (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩)))))
  have hyV : y ∈ V := mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
    (.inl (ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩)))))
  let Rsw : ZFSet.{u} → ZFSet.{u} → Prop := fun u v ↦
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ (u ≠ x ∧ u ≠ y ∧ v = u)
  let φ := (V.prod V).sep (fun p ↦ ∃ u ∈ V, ∃ v ∈ V, p = ZFSet.pair u v ∧ Rsw u v)
  have hφM : φ ∈ M := sep_graph_mem hM hVM hVM (R := Rsw) <|
    ((ZFClass.IsDef.of_const_eq 1 ⟨x, hxM⟩).and (ZFClass.IsDef.of_const_eq 0 ⟨y, hyM⟩)).or <|
    ((ZFClass.IsDef.of_const_eq 1 ⟨y, hyM⟩).and (ZFClass.IsDef.of_const_eq 0 ⟨x, hxM⟩)).or <|
    (ZFClass.IsDef.of_const_eq 1 ⟨x, hxM⟩).not.and <|
      (ZFClass.IsDef.of_const_eq 1 ⟨y, hyM⟩).not.and (ZFClass.IsDef.of_eq 0 1)
  let σ := Equiv.swap (⟨x, hxV⟩ : ↥V) ⟨y, hyV⟩
  obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn
  have hadj : ∀ z ∈ A, ∀ hzV, (zfSimpleGraph V E).Adj ⟨z, hzV⟩ (h11SpineV hT.1 m) :=
    fun z hzA hzV ↦ (h11_adj_x_iff hdisj hT hdisjT hnA hzA hzV _).mpr rfl
  have hfixt : σ (h11SpineV hT.1 m) = h11SpineV hT.1 m := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
      ⟨(show (h11SpineV (fam := fam) hT.1 m).1 = x from Subtype.ext_iff.mp h) ▸
        h11SpineV_mem_T hT.1 m, ZFSet.mem_sUnion.mpr ⟨A, hAR, hx⟩⟩))
    (fun h ↦ ZFSet.notMem_empty y (hdisjT ▸ ZFSet.mem_inter.mpr
      ⟨(show (h11SpineV (fam := fam) hT.1 m).1 = y from Subtype.ext_iff.mp h) ▸
        h11SpineV_mem_T hT.1 m, ZFSet.mem_sUnion.mpr ⟨A, hAR, hy⟩⟩))
  have hAdj_side : ∀ {a b : ↥V}, (a = ⟨x, hxV⟩ ∨ a = ⟨y, hyV⟩) →
      (zfSimpleGraph V E).Adj a b → (zfSimpleGraph V E).Adj (σ a) (σ b) :=
    fun {a b} ha huv ↦ by
      rcases ha with rfl | rfl
      · have hbt := (h11_adj_x_iff hdisj hT hdisjT hnA hx hxV b).mp huv
        subst hbt; rw [Equiv.swap_apply_left, hfixt]; exact hadj y hy hyV
      · have hbt := (h11_adj_x_iff hdisj hT hdisjT hnA hy hyV b).mp huv
        subst hbt; rw [Equiv.swap_apply_right, hfixt]; exact hadj x hx hxV
  have hAdj_imp : ∀ u v : ↥V, (zfSimpleGraph V E).Adj u v →
      (zfSimpleGraph V E).Adj (σ u) (σ v) := fun u v huv ↦ by
    by_cases hu : u = ⟨x, hxV⟩ ∨ u = ⟨y, hyV⟩
    · exact hAdj_side hu huv
    · by_cases hv : v = ⟨x, hxV⟩ ∨ v = ⟨y, hyV⟩
      · exact (hAdj_side hv huv.symm).symm
      · push Not at hu hv
        rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
        exact huv
  let iso : zfSimpleGraph V E ≃g zfSimpleGraph V E := ⟨σ, fun {u v} ↦ ⟨fun h ↦ by
      have h' := hAdj_imp (σ u) (σ v) h
      simpa only [σ, Equiv.swap_apply_self] using h', fun h ↦ hAdj_imp u v h⟩⟩
  have hφEq : φ = mapToZFFunc iso.toEquiv := by
    ext p; rw [mem_mapToZFFunc]
    refine ⟨fun hp ↦ ?_, fun ⟨u, hp⟩ ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hp).1
      refine ⟨⟨u, hu⟩, congrArg (ZFSet.pair u) ?_⟩
      change v = (σ ⟨u, hu⟩).1
      rcases (mem_sep_pair_iff (R := Rsw) hu hv).mp hp with
          ⟨hux, hvy⟩ | ⟨huy, hvx⟩ | ⟨h1, h2, hvu⟩
      · rw [hvy, show (⟨u, hu⟩ : ↥V) = ⟨x, hxV⟩ from Subtype.ext hux, Equiv.swap_apply_left]
      · rw [hvx, show (⟨u, hu⟩ : ↥V) = ⟨y, hyV⟩ from Subtype.ext huy, Equiv.swap_apply_right]
      · rw [hvu, Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Subtype.ext_iff.mp h))
          (fun h ↦ h2 (Subtype.ext_iff.mp h))]
    · subst hp
      refine (mem_sep_pair_iff (R := Rsw) u.2 (σ u).2).mpr ?_
      by_cases hux : u.1 = x
      · have hu' : u = ⟨x, hxV⟩ := Subtype.ext hux; subst hu'; exact .inl ⟨rfl, by simp [σ]⟩
      · by_cases huy : u.1 = y
        · have hu' : u = ⟨y, hyV⟩ := Subtype.ext huy; subst hu'
          exact .inr (.inl ⟨rfl, by simp [σ]⟩)
        · exact .inr (.inr ⟨hux, huy, congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hux (congrArg Subtype.val h)) (fun h ↦ huy (congrArg Subtype.val h)))⟩)
  refine ⟨φ, (isZFAutomorphism_iff_exists_iso (h11Graph_isZFGraph hT.isZFInjection hdisjT)).mpr
      ⟨hφM, iso, hφEq⟩,
    (mem_sep_pair_iff (R := Rsw) hxV hyV).mpr (.inl ⟨rfl, rfl⟩),
    (mem_sep_pair_iff (R := Rsw) hyV hxV).mpr (.inr (.inl ⟨rfl, rfl⟩)),
    fun z hz hzx hzy ↦ (mem_sep_pair_iff (R := Rsw) hz hz).mpr (.inr (.inr ⟨hzx, hzy, rfl⟩))⟩

/-- **Claim 4.8**: For each `n ∈ ω` and `x ∈ A_n`, the automorphism orbit of `x` in
$H_1^1(\mathcal{A}, T)$ inside `M` equals `A_n`. -/
theorem h11_zfAutOrbit_eq (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {n A x : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hnA : ZFSet.pair n A ∈ fam) (hx : x ∈ A) :
    zfAutOrbit M (h11Verts fam T) (h11Edges fam T T_fn) x = (A : Set ZFSet.{u}) := by
  ext y; rw [mem_zfAutOrbit, SetLike.mem_coe]
  refine ⟨fun ⟨hyV, φ, hφ, hxy⟩ ↦ ?_, fun hyA ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hn
    obtain ⟨_, hφBij, hφAdj⟩ := isZFAutomorphism_iff.mp hφ
    have hfix := h11_aut_fixes_spine hfam hne hdisj hT hdisjT hφ
    let tV := h11SpineV (fam := fam) hT.1 m
    have htt := hfix.2.2 (natZF m) (natZF_mem_omega m) tV.1 (pair_mem_h11SpineV hT.1 m)
    have hxU : x ∈ (zfRange fam).sUnion :=
      ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨natZF m, hnA⟩, hx⟩
    have hxV : x ∈ h11Verts fam T := mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
      (.inl hxU))))
    have hnot_fix : ∀ w ∈ h11Verts fam T, ZFSet.pair w w ∈ φ → w ≠ x → y ≠ w :=
      fun w hw hww hwx hyw ↦ hwx (hφBij.2.1 x hxV w hw y hxy (hyw ▸ hww)).symm
    have hyt_ne : y ≠ tV.1 := hnot_fix tV.1 tV.2 htt fun h ↦ ZFSet.notMem_empty x
      (hdisjT ▸ ZFSet.mem_inter.mpr ⟨h ▸ h11SpineV_mem_T hT.1 m, hxU⟩)
    have htxE : ({tV.1, x} : ZFSet.{u}) ∈ h11Edges fam T T_fn := h1Edges_subset_h11Edges
      (mem_h1Edges_iff.mpr (.inr ⟨natZF m, natZF_mem_omega m, tV.1, A,
        pair_mem_h11SpineV hT.1 m, hnA, x, hx, rfl⟩))
    have hadj : (zfSimpleGraph _ _).Adj tV ⟨y, hyV⟩ := zfSimpleGraph_adj.mpr
      ⟨fun h ↦ hyt_ne (congrArg Subtype.val h).symm,
        (hφAdj tV.1 tV.2 x hxV tV.1 tV.2 y hyV htt hxy).mp htxE⟩
    rcases (h11_adj_spine_iff hfam hT hdisjT m ⟨y, hyV⟩).mp hadj with hprev | hnext | hyB
    · exfalso; refine hnot_fix _ (h11SpinePrev hT.1 m).2 ?_ ?_ (Subtype.ext_iff.mp hprev)
      · cases m with
        | zero => exact hfix.2.1
        | succ k => exact hfix.2.2 (natZF k) (natZF_mem_omega k) _ (pair_mem_h11SpineV hT.1 k)
      · cases m with
        | zero =>
          exact fun h ↦ h11Tp_notMem_g1Verts fam T
            ((show h11Tp fam T = x from h) ▸ mem_g1Verts_iff.mpr (.inl hxU))
        | succ k => exact fun h ↦ ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨h ▸ h11SpineV_mem_T hT.1 k, hxU⟩)
    · exfalso
      exact hnot_fix _ (h11SpineV hT.1 (m + 1)).2
        (hfix.2.2 (natZF (m + 1)) (natZF_mem_omega (m + 1)) _ (pair_mem_h11SpineV hT.1 (m + 1)))
        (fun h ↦ ZFSet.notMem_empty x (hdisjT ▸ ZFSet.mem_inter.mpr
          ⟨h ▸ h11SpineV_mem_T hT.1 (m + 1), hxU⟩))
        (Subtype.ext_iff.mp hnext)
    · rwa [← (hfam.2 (natZF m) (natZF_mem_omega m)).unique (pair_mem_h11Block hfam m) hnA]
  · obtain ⟨φ, hφ, hxy, _⟩ := h11_swap_aut hM hfamM hTM hdisj hT hdisjT hn hnA hx hyA
    exact ⟨mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr
      (.inl (ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨n, hnA⟩, hyA⟩))))), φ, hφ, hxy⟩

/-! ### 4. Claim 4.9 and `(6) ⇒ (1)` (Distinguishing Number) -/

private lemma h11_aut_fixes_of_notMem_sUnion (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅)
    {φ u v : ZFSet.{u}} (hφ : IsZFAutomorphism M (h11Verts fam T) (h11Edges fam T T_fn) φ)
    (hu : u ∈ h11Verts fam T) (huX : u ∉ (zfRange fam).sUnion)
    (huv : ZFSet.pair u v ∈ φ) : u = v := by
  obtain ⟨_, hφBij, _⟩ := isZFAutomorphism_iff.mp hφ
  have hfix := h11_aut_fixes_spine hfam hne hdisj hT hdisjT hφ
  rcases mem_h11Verts_iff.mp hu with rfl | rfl | huG1
  · exact ((hφBij.1.2 _ hu).unique huv hfix.1).symm
  · exact ((hφBij.1.2 _ hu).unique huv hfix.2.1).symm
  · rcases mem_g1Verts_iff.mp huG1 with huX' | huT
    · exact (huX huX').elim
    · obtain ⟨n, hnω, hnu⟩ := hT.2.2 u huT
      exact ((hφBij.1.2 u hu).unique huv (hfix.2.2 n hnω u hnu)).symm

private lemma extend_drop_three_const (hM : M.IsZFModel) {D S C₀ C₁ h c₀ : ZFSet.{u}}
    (hDM : D ∈ M) (hSM : S ∈ M) (hC₁M : C₁ ∈ M) (hhM : h ∈ M) (hc₀M : c₀ ∈ M)
    (hsubS : S ⊆ D) (hsubC : C₀ ⊆ C₁) (hc₀C₁ : c₀ ∈ C₁) (hhFn : ZFSet.IsFunc S C₀ h) :
    ∃ h₁ ∈ M, ZFSet.IsFunc D C₁ h₁ ∧
      (∀ z ∈ S, ∀ c, ZFSet.pair z c ∈ h₁ ↔ ZFSet.pair z c ∈ h) ∧
      (∀ z ∈ D, z ∉ S → ∀ c, ZFSet.pair z c ∈ h₁ ↔ c = c₀) := by
  let Rh₁ : ZFSet.{u} → ZFSet.{u} → Prop := fun z c ↦
    (z ∈ S ∧ ZFSet.pair z c ∈ h) ∨ (z ∉ S ∧ c = c₀)
  let h₁ := (D.prod C₁).sep (fun p ↦ ∃ z ∈ D, ∃ c ∈ C₁, p = ZFSet.pair z c ∧ Rh₁ z c)
  have hh₁M : h₁ ∈ M := sep_graph_mem hM hDM hC₁M (R := Rh₁) <|
    ((ZFClass.IsDef.of_mem_const 1 ⟨S, hSM⟩).and
      (ZFClass.isDef_pairMem_const hM ⟨h, hhM⟩ 1 0)).or
    ((ZFClass.IsDef.of_mem_const 1 ⟨S, hSM⟩).not.and
      (ZFClass.IsDef.of_const_eq 0 ⟨c₀, hc₀M⟩))
  have hS_iff : ∀ {z}, z ∈ S → ∀ c, ZFSet.pair z c ∈ h₁ ↔ ZFSet.pair z c ∈ h := fun hzS c ↦
    ⟨fun hzc ↦ by
      have hcC₁ := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hzc).1).2
      rcases (mem_sep_pair_iff (R := Rh₁) (hsubS hzS) hcC₁).mp hzc with
          ⟨_, hch⟩ | ⟨hnot, _⟩
      exacts [hch, (hnot hzS).elim],
    fun hzc ↦ (mem_sep_pair_iff (R := Rh₁) (hsubS hzS)
      (hsubC (ZFSet.pair_mem_prod.mp (hhFn.1 hzc)).2)).mpr (.inl ⟨hzS, hzc⟩)⟩
  have hnotS_iff : ∀ {z}, z ∈ D → z ∉ S → ∀ c, ZFSet.pair z c ∈ h₁ ↔ c = c₀ :=
    fun hzD hzS c ↦ ⟨fun hzc ↦ by
      have hcC₁ := (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hzc).1).2
      rcases (mem_sep_pair_iff (R := Rh₁) hzD hcC₁).mp hzc with ⟨hx, _⟩ | ⟨_, rfl⟩
      exacts [(hzS hx).elim, rfl],
    fun hc ↦ hc ▸ (mem_sep_pair_iff (R := Rh₁) hzD hc₀C₁).mpr (.inr ⟨hzS, rfl⟩)⟩
  refine ⟨h₁, hh₁M, ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun z hzD ↦ ?_⟩,
    fun _ hzS c ↦ hS_iff hzS c, fun _ hzD hzS c ↦ hnotS_iff hzD hzS c⟩
  by_cases hzS : z ∈ S
  · obtain ⟨c, hzc, huniq⟩ := hhFn.2 z hzS
    exact ⟨c, (hS_iff hzS c).mpr hzc, fun c' hc' ↦ huniq c' ((hS_iff hzS c').mp hc')⟩
  · exact ⟨c₀, (hnotS_iff hzD hzS c₀).mpr rfl, fun c' hc' ↦ (hnotS_iff hzD hzS c').mp hc'⟩

/-- **Claim 4.9**: When `fam` has no partial choice function in `M`, $H_1^1(\mathcal{A}, T)$ has
no distinguishing number in `M`. -/
theorem h11_not_hasDistinguishingNumber (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    ¬ HasDistinguishingNumber M (h11Verts fam T) (h11Edges fam T T_fn) := by
  rw [hasDistinguishingNumber_iff_of_isZFModel hM]
  rintro ⟨C, hCM, hcol, hmin⟩
  obtain ⟨f, hfcol⟩ := isZFDistinguishingVertexColorable_iff.mp hcol
  obtain ⟨_, hfM, hf, hfdist⟩ := isZFDistinguishingVertexColoring_iff.mp hfcol
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let V := h11Verts fam T; let E := h11Edges fam T T_fn
  have hVM : V ∈ M := h11Verts_mem hM hfamM hTM
  let X := (zfRange fam).sUnion; have hXM : X ∈ M := hrud.sUnion_mem (zfRange_mem hM hfamM)
  let fX := restrictFunc X f; have hfXM : fX ∈ M := restrictFunc_mem hM hXM hfM
  have hfXFn := isFunc_restrictFunc hf fun _ h ↦ mem_h11Verts_iff.mpr (.inr (.inr
    (mem_g1Verts_iff.mpr (.inl h))))
  have hfXInj : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam →
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ c, ZFSet.pair x c ∈ fX → ¬ ZFSet.pair y c ∈ fX := by
    intro i hi A hiA x hx y hy hne_xy c hxc hyc
    obtain ⟨φ, hφ, hxy, hyx, hfix⟩ := h11_swap_aut hM hfamM hTM hdisj hT hdisjT hi hiA hx hy
    obtain ⟨_, hφBij, _⟩ := isZFAutomorphism_iff.mp hφ
    have hpres : ∀ u ∈ V, ∀ v ∈ V, ZFSet.pair u v ∈ φ →
        ∀ c', ZFSet.pair u c' ∈ f → ZFSet.pair v c' ∈ f := fun u hu v hv huv c' huc' ↦ by
      by_cases hux : u = x
      · subst hux
        have hvy : v = y := (hφBij.1.2 u hu).unique huv hxy
        have hcEq : c' = c := (hf.2 u hu).unique huc' (pair_mem_restrictFunc_iff.mp hxc).2
        subst hvy; subst hcEq; exact (pair_mem_restrictFunc_iff.mp hyc).2
      · by_cases huy : u = y
        · subst huy
          have hvx : v = x := (hφBij.1.2 u hu).unique huv hyx
          have hcEq : c' = c := (hf.2 u hu).unique huc' (pair_mem_restrictFunc_iff.mp hyc).2
          subst hvx; subst hcEq; exact (pair_mem_restrictFunc_iff.mp hxc).2
        · have hvu : v = u := (hφBij.1.2 u hu).unique huv (hfix u hu hux huy)
          exact hvu ▸ huc'
    have hid := hfdist φ hφ hpres
    obtain ⟨w, _, hw⟩ := mem_zfId_iff_local.mp (hid ▸ hxy)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hw
    exact hne_xy rfl
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, _, h, hhM, hhFn, hhInj, _, hlt12, _⟩ :=
    fiberwise_inj_drop_three hM hfamM hfam hne hfin hdisj hno hCM hfXM hfXFn hfXInj
  let Rf := zfRange fX; have hRfM : Rf ∈ M := zfRange_mem hM hfXM
  let C₁ := Rf \ {c₁, c₂}
  have hc₀M := htr.mem_of_mem hRfM hc₀; have hc₁M := htr.mem_of_mem hRfM hc₁
  have hc₂M := htr.mem_of_mem hRfM hc₂
  have hC₁M : C₁ ∈ M := hrud.sdiff_mem hRfM (hrud.upair_mem hc₁M hc₂M)
  have hc₀C₁ : c₀ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₀, fun he ↦
    (mem_upair_iff.mp he).elim h01 h02⟩
  have hsubC : Rf \ {c₀, c₁, c₂} ⊆ C₁ := fun _ hz ↦
    let ⟨hzR, hz3⟩ := ZFSet.mem_sdiff.mp hz
    ZFSet.mem_sdiff.mpr ⟨hzR, fun he ↦ hz3 (ZFSet.mem_insert_of_mem _ he)⟩
  have hXsubV : X ⊆ V :=
    fun _ h ↦ mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr (.inl h))))
  obtain ⟨h₁, hh₁M, hh₁Fn, hmem_X, _⟩ := extend_drop_three_const hM hVM hXM hC₁M hhM hc₀M
    hXsubV hsubC hc₀C₁ hhFn
  have hdist₁ : IsZFDistinguishingVertexColoring M V E C₁ h₁ := by
    refine isZFDistinguishingVertexColoring_iff.mpr ⟨hC₁M, hh₁M, hh₁Fn, fun φ hφ hpres ↦ ?_⟩
    refine aut_eq_zfId_of_fixes hφ fun u hu v hv huv ↦ ?_
    by_cases huX : u ∈ X
    · obtain ⟨A, hAR, huA⟩ := ZFSet.mem_sUnion.mp huX
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      have hvA : v ∈ A := by
        have hmemOrb : v ∈ zfAutOrbit M V E u := mem_zfAutOrbit.mpr ⟨hv, φ, hφ, huv⟩
        rwa [h11_zfAutOrbit_eq hM hfamM hTM hfam hne hdisj hT hdisjT hnω hnA huA] at hmemOrb
      have hvX : v ∈ X := ZFSet.mem_sUnion.mpr ⟨A, hAR, hvA⟩
      obtain ⟨c, huc, _⟩ := hhFn.2 u huX
      have hvc : ZFSet.pair v c ∈ h := (hmem_X v hvX c).mp
        (hpres u hu v hv huv c ((hmem_X u huX c).mpr huc))
      by_contra hne_uv
      exact hhInj n hnω A hnA u huA v hvA hne_uv c huc hvc
    · exact h11_aut_fixes_of_notMem_sUnion hfam hne hdisj hT hdisjT hφ hu huX huv
  exact not_cardLE_of_cardLT hM hC₁M hCM hlt12
    (hmin C₁ hC₁M (isZFDistinguishingVertexColorable_iff.mpr ⟨h₁, hdist₁⟩))

/-- Existence of distinguishing numbers for all infinite locally finite connected graphs implies
König's lemma in `M` (`(6) ⇒ (1)`). -/
theorem satisfiesILFCDistinguishingNumber_implies_konig (hM : M.IsZFModel)
    (hc : SatisfiesILFCDistinguishingNumber M) : SatisfiesKonigRayChoice M := by
  refine (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr (by_contra fun hno ↦ ?_)
  obtain ⟨fam, hfamM, hfamFn, hne, hfin, hdisj, hnoPCF⟩ :=
    exists_disjoint_omega_family_not_hasPartialChoiceFunc hM hno
  obtain ⟨T, hTM, T_fn, hTFnM, hTBij, hdisjT⟩ :=
    exists_disjoint_seq_avoid hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))
  exact h11_not_hasDistinguishingNumber hM hfamM hTM hfamFn hne hfin hdisj hnoPCF hTBij hdisjT
    (satisfiesILFCDistinguishingNumber_iff.mp hc _ (h11Verts_mem hM hfamM hTM) _
      (h11Edges_mem hM hfamM hTM hTFnM) (h11Graph_isZFGraph hTBij.isZFInjection hdisjT)
      (h11Graph_isZFInfinite hTBij.isZFInjection)
      (h11Graph_isZFLocallyFinite hfamFn hfin hdisj hTBij hdisjT)
      (h11Graph_isZFConnected hfamFn hTBij hdisjT))

/-! ### 5. Claim 4.10 and `(7) ⇒ (1)` (Distinguishing Index) -/

/-- **Claim 4.10**: When `fam` has no partial choice function in `M`, $H_1^1(\mathcal{A}, T)$ has
no distinguishing index in `M`. -/
theorem h11_not_hasDistinguishingIndex (hM : M.IsZFModel) (hfamM : fam ∈ M) (hTM : T ∈ M)
    (hTFnM : T_fn ∈ M) (hfam : ZFSet.IsFunc ZFSet.omega U fam)
    (hne : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → A ≠ ∅)
    (hfin : ∀ i ∈ ZFSet.omega, ∀ A, ZFSet.pair i A ∈ fam → Finite ↥A)
    (hdisj : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, i ≠ j → ∀ A B,
      ZFSet.pair i A ∈ fam → ZFSet.pair j B ∈ fam → A ∩ B = ∅)
    (hno : ¬ HasPartialChoiceFunc M (zfRange fam))
    (hT : ZFSet.IsZFBijection ZFSet.omega T T_fn) (hdisjT : T ∩ (zfRange fam).sUnion = ∅) :
    ¬ HasDistinguishingIndex M (h11Verts fam T) (h11Edges fam T T_fn) := by
  rw [hasDistinguishingIndex_iff_of_isZFModel hM]
  rintro ⟨C, hCM, hcol, hmin⟩
  obtain ⟨f, hfcol⟩ := isZFDistinguishingEdgeColorable_iff.mp hcol
  obtain ⟨_, hfM, hf, hfdist⟩ := isZFDistinguishingEdgeColoring_iff.mp hfcol
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let V := h11Verts fam T; let E := h11Edges fam T T_fn
  have hVM : V ∈ M := h11Verts_mem hM hfamM hTM
  have hEM : E ∈ M := h11Edges_mem hM hfamM hTM hTFnM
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
  have hBsub : B ⊆ E := fun _ h ↦ h1Edges_subset_h11Edges (crossEdgesFam_sUnion_subset_h1Edges h)
  let fB := restrictFunc B f; have hfBM : fB ∈ M := restrictFunc_mem hM hBM hfM
  have hfBFn := isFunc_restrictFunc hf hBsub
  have hfBInj : ∀ i ∈ ZFSet.omega, ∀ Bi, ZFSet.pair i Bi ∈ Bfam → ∀ e₁ ∈ Bi, ∀ e₂ ∈ Bi,
      e₁ ≠ e₂ → ∀ c, ZFSet.pair e₁ c ∈ fB → ¬ ZFSet.pair e₂ c ∈ fB := by
    intro i hi Bi hiBi e₁ he₁ e₂ he₂ hne_e c hc₁ hc₂
    obtain ⟨_, t, A, hit, hiA, rfl⟩ := pair_mem_crossEdgesFam_iff.mp hiBi
    obtain ⟨x, hx, rfl⟩ := mem_crossEdgesBlock_iff.mp he₁
    obtain ⟨y, hy, rfl⟩ := mem_crossEdgesBlock_iff.mp he₂
    have hxy : x ≠ y := fun h ↦ hne_e (congrArg (fun z ↦ ({t, z} : ZFSet.{u})) h)
    obtain ⟨φ, hφ, hxyφ, hyxφ, hfix⟩ :=
      h11_swap_aut hM hfamM hTM hdisj hT hdisjT hi hiA hx hy
    obtain ⟨_, hφBij, _⟩ := isZFAutomorphism_iff.mp hφ
    have htT : t ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 hit)).2
    have htx_ne : t ≠ x := fun h ↦ ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr
      ⟨htT, h ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hx⟩⟩)
    have hty_ne : t ≠ y := fun h ↦ ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr
      ⟨htT, h ▸ ZFSet.mem_sUnion.mpr ⟨A, mem_zfRange.mpr ⟨i, hiA⟩, hy⟩⟩)
    have htV : t ∈ V := mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr (.inr htT))))
    have httφ : ZFSet.pair t t ∈ φ := hfix t htV htx_ne hty_ne
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hi
    have hpres : ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, ({u, v} : ZFSet.{u}) ∈ E →
        ZFSet.pair u u' ∈ φ → ZFSet.pair v v' ∈ φ →
        ∀ c', ZFSet.pair ({u, v} : ZFSet.{u}) c' ∈ f → ZFSet.pair ({u', v'} : ZFSet.{u}) c' ∈ f :=
      fun u hu v hv u' _ v' _ huvE huu' hvv' c' hc' ↦ by
        have hswap_side : ∀ a ∈ V, ∀ b ∈ V, ∀ a' ∈ V, ∀ b' ∈ V, (a = x ∨ a = y) →
            ({a, b} : ZFSet.{u}) ∈ E → ZFSet.pair a a' ∈ φ → ZFSet.pair b b' ∈ φ →
            ZFSet.pair ({a, b} : ZFSet.{u}) c' ∈ f →
            ZFSet.pair ({a', b'} : ZFSet.{u}) c' ∈ f :=
          fun a ha b hb a' _ b' _ ha2 habE haa' hbb' hac' ↦ by
            have hab_ne : a ≠ b := fun h ↦ by
              obtain ⟨p, _, q, _, hne, heq⟩ :=
                isZFGraph_iff.mp (h11Graph_isZFGraph hT.isZFInjection hdisjT) _ habE
              rw [h] at heq
              rcases upair_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
            have hb_eq : b = t := by
              rcases ha2 with ha_eq | ha_eq
              · have hxV' : x ∈ V := ha_eq ▸ ha
                have hAdj : (zfSimpleGraph V E).Adj ⟨x, hxV'⟩ ⟨b, hb⟩ :=
                  zfSimpleGraph_adj.mpr ⟨fun h ↦ hab_ne (ha_eq.trans (Subtype.mk.inj h)),
                    ha_eq ▸ habE⟩
                exact (Subtype.ext_iff.mp ((h11_adj_x_iff hdisj hT hdisjT hiA hx hxV'
                  ⟨b, hb⟩).mp hAdj)).trans (h11SpineV_eq_of_pair hT.1 hit)
              · have hyV' : y ∈ V := ha_eq ▸ ha
                have hAdj : (zfSimpleGraph V E).Adj ⟨y, hyV'⟩ ⟨b, hb⟩ :=
                  zfSimpleGraph_adj.mpr ⟨fun h ↦ hab_ne (ha_eq.trans (Subtype.mk.inj h)),
                    ha_eq ▸ habE⟩
                exact (Subtype.ext_iff.mp ((h11_adj_x_iff hdisj hT hdisjT hiA hy hyV'
                  ⟨b, hb⟩).mp hAdj)).trans (h11SpineV_eq_of_pair hT.1 hit)
            have hb'_eq : b' = t := (hφBij.1.2 t htV).unique (hb_eq ▸ hbb') httφ
            rw [hb_eq] at hac'; rw [hb'_eq]
            rcases ha2 with ha_eq | ha_eq
            · have ha'_eq : a' = y := (hφBij.1.2 x (ha_eq ▸ ha)).unique (ha_eq ▸ haa') hxyφ
              have hcEq : c' = c := (hf.2 _ (ha_eq ▸ hb_eq ▸ habE)).unique (ha_eq ▸ hac')
                (upair_comm t x ▸ (pair_mem_restrictFunc_iff.mp hc₁).2)
              rw [ha'_eq, hcEq, upair_comm y t]; exact (pair_mem_restrictFunc_iff.mp hc₂).2
            · have ha'_eq : a' = x := (hφBij.1.2 y (ha_eq ▸ ha)).unique (ha_eq ▸ haa') hyxφ
              have hcEq : c' = c := (hf.2 _ (ha_eq ▸ hb_eq ▸ habE)).unique (ha_eq ▸ hac')
                (upair_comm t y ▸ (pair_mem_restrictFunc_iff.mp hc₂).2)
              rw [ha'_eq, hcEq, upair_comm x t]; exact (pair_mem_restrictFunc_iff.mp hc₁).2
        by_cases hu2 : u = x ∨ u = y
        · exact hswap_side u hu v hv u' ‹_› v' ‹_› hu2 huvE huu' hvv' hc'
        · by_cases hv2 : v = x ∨ v = y
          · rw [upair_comm u' v']
            exact hswap_side v hv u hu v' ‹_› u' ‹_› hv2 (upair_comm u v ▸ huvE) hvv' huu'
              (upair_comm u v ▸ hc')
          · push Not at hu2 hv2
            have hu'_eq : u' = u := (hφBij.1.2 u hu).unique huu' (hfix u hu hu2.1 hu2.2)
            have hv'_eq : v' = v := (hφBij.1.2 v hv).unique hvv' (hfix v hv hv2.1 hv2.2)
            subst hu'_eq; subst hv'_eq; exact hc'
    have hid := hfdist φ hφ hpres
    obtain ⟨w, _, hw⟩ := mem_zfId_iff_local.mp (hid ▸ hxyφ)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hw
    exact hxy rfl
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, _, h, hhM, hhFn, hhInj, _, hlt12, _⟩ :=
    fiberwise_inj_drop_three hM hBfamM hBfamFn hBne hBfin hBdisj hBno hCM hfBM hfBFn hfBInj
  let Rf := zfRange fB; have hRfM : Rf ∈ M := zfRange_mem hM hfBM
  let C₁ := Rf \ {c₁, c₂}
  have hc₀M := htr.mem_of_mem hRfM hc₀; have hc₁M := htr.mem_of_mem hRfM hc₁
  have hc₂M := htr.mem_of_mem hRfM hc₂
  have hC₁M : C₁ ∈ M := hrud.sdiff_mem hRfM (hrud.upair_mem hc₁M hc₂M)
  have hc₀C₁ : c₀ ∈ C₁ := ZFSet.mem_sdiff.mpr ⟨hc₀, fun he ↦
    (mem_upair_iff.mp he).elim h01 h02⟩
  have hsubC : Rf \ {c₀, c₁, c₂} ⊆ C₁ := fun _ hz ↦
    let ⟨hzR, hz3⟩ := ZFSet.mem_sdiff.mp hz
    ZFSet.mem_sdiff.mpr ⟨hzR, fun he ↦ hz3 (ZFSet.mem_insert_of_mem _ he)⟩
  obtain ⟨h₁, hh₁M, hh₁Fn, hmem_B, _⟩ := extend_drop_three_const hM hEM hBM hC₁M hhM hc₀M
    hBsub hsubC hc₀C₁ hhFn
  have hdist₁ : IsZFDistinguishingEdgeColoring M V E C₁ h₁ := by
    refine isZFDistinguishingEdgeColoring_iff.mpr ⟨hC₁M, hh₁M, hh₁Fn, fun φ hφ hpres ↦ ?_⟩
    refine aut_eq_zfId_of_fixes hφ fun u hu v hv huv ↦ ?_
    have hfix := h11_aut_fixes_spine hfam hne hdisj hT hdisjT hφ
    by_cases huX : u ∈ (zfRange fam).sUnion
    · obtain ⟨A, hAR, huA⟩ := ZFSet.mem_sUnion.mp huX
      obtain ⟨n, hnA⟩ := mem_zfRange.mp hAR
      have hnω := (ZFSet.pair_mem_prod.mp (hfam.1 hnA)).1
      obtain ⟨t, hnt, _⟩ := hT.1.2 n hnω
      have htT : t ∈ T := (ZFSet.pair_mem_prod.mp (hT.1.1 hnt)).2
      have htV : t ∈ V := mem_h11Verts_iff.mpr (.inr (.inr (mem_g1Verts_iff.mpr (.inr htT))))
      have hvA : v ∈ A := by
        have hmemOrb : v ∈ zfAutOrbit M V E u := mem_zfAutOrbit.mpr ⟨hv, φ, hφ, huv⟩
        rwa [h11_zfAutOrbit_eq hM hfamM hTM hfam hne hdisj hT hdisjT hnω hnA huA] at hmemOrb
      have hBi : ZFSet.pair n (crossEdgesBlock t A) ∈ Bfam :=
        pair_mem_crossEdgesFam_iff.mpr ⟨hnω, t, A, hnt, hnA, rfl⟩
      have htuB : ({t, u} : ZFSet.{u}) ∈ B := ZFSet.mem_sUnion.mpr
        ⟨crossEdgesBlock t A, mem_zfRange.mpr ⟨n, hBi⟩, mem_crossEdgesBlock_iff.mpr ⟨u, huA, rfl⟩⟩
      have htvB : ({t, v} : ZFSet.{u}) ∈ B := ZFSet.mem_sUnion.mpr
        ⟨crossEdgesBlock t A, mem_zfRange.mpr ⟨n, hBi⟩, mem_crossEdgesBlock_iff.mpr ⟨v, hvA, rfl⟩⟩
      obtain ⟨c, htuc, _⟩ := hhFn.2 ({t, u} : ZFSet.{u}) htuB
      have htvc : ZFSet.pair ({t, v} : ZFSet.{u}) c ∈ h := (hmem_B _ htvB c).mp
        (hpres t htV u hu t htV v hv (hBsub htuB) (hfix.2.2 n hnω t hnt) huv c
          ((hmem_B _ htuB c).mpr htuc))
      by_contra hne_uv
      have hene : ({t, u} : ZFSet.{u}) ≠ {t, v} := fun heq ↦ by
        rcases upair_eq_iff.mp heq with ⟨_, rfl⟩ | ⟨htu, _⟩
        · exact hne_uv rfl
        · exact ZFSet.notMem_empty t (hdisjT ▸ ZFSet.mem_inter.mpr
            ⟨htT, htu ▸ ZFSet.mem_sUnion.mpr ⟨A, hAR, hvA⟩⟩)
      exact hhInj n hnω (crossEdgesBlock t A) hBi
        {t, u} (mem_crossEdgesBlock_iff.mpr ⟨u, huA, rfl⟩)
        {t, v} (mem_crossEdgesBlock_iff.mpr ⟨v, hvA, rfl⟩) hene c htuc htvc
    · exact h11_aut_fixes_of_notMem_sUnion hfam hne hdisj hT hdisjT hφ hu huX huv
  exact not_cardLE_of_cardLT hM hC₁M hCM hlt12
    (hmin C₁ hC₁M (isZFDistinguishingEdgeColorable_iff.mpr ⟨h₁, hdist₁⟩))

/-- Existence of distinguishing indices for all infinite locally finite connected graphs implies
König's lemma in `M` (`(7) ⇒ (1)`). -/
theorem satisfiesILFCDistinguishingIndex_implies_konig (hM : M.IsZFModel)
    (hc : SatisfiesILFCDistinguishingIndex M) : SatisfiesKonigRayChoice M := by
  refine (satisfiesKonigRayChoice_iff_satisfiesCountableACFin hM).mpr (by_contra fun hno ↦ ?_)
  obtain ⟨fam, hfamM, hfamFn, hne, hfin, hdisj, hnoPCF⟩ :=
    exists_disjoint_omega_family_not_hasPartialChoiceFunc hM hno
  obtain ⟨T, hTM, T_fn, hTFnM, hTBij, hdisjT⟩ :=
    exists_disjoint_seq_avoid hM (hM.isRudimentaryClosed.sUnion_mem (zfRange_mem hM hfamM))
  exact h11_not_hasDistinguishingIndex hM hfamM hTM hTFnM hfamFn hne hfin hdisj
    hnoPCF hTBij hdisjT
    (satisfiesILFCDistinguishingIndex_iff.mp hc _ (h11Verts_mem hM hfamM hTM) _
      (h11Edges_mem hM hfamM hTM hTFnM) (h11Graph_isZFGraph hTBij.isZFInjection hdisjT)
      (h11Graph_isZFInfinite hTBij.isZFInjection)
      (h11Graph_isZFLocallyFinite hfamFn hfin hdisj hTBij hdisjT)
      (h11Graph_isZFConnected hfamFn hTBij hdisjT))

/-! ### 6. Complete Theorem 4.2 Equivalence -/

/-- König's lemma is equivalent to every infinite locally finite connected graph having a
distinguishing number in `M` (`(1) ⇔ (6)`). -/
theorem satisfiesKonigRayChoice_iff_satisfiesILFCDistinguishingNumber (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesILFCDistinguishingNumber M :=
  ⟨konig_implies_satisfiesILFCDistinguishingNumber hM,
    satisfiesILFCDistinguishingNumber_implies_konig hM⟩

/-- König's lemma is equivalent to every infinite locally finite connected graph having a
distinguishing index in `M` (`(1) ⇔ (7)`). -/
theorem satisfiesKonigRayChoice_iff_satisfiesILFCDistinguishingIndex (hM : M.IsZFModel) :
    SatisfiesKonigRayChoice M ↔ SatisfiesILFCDistinguishingIndex M :=
  ⟨konig_implies_satisfiesILFCDistinguishingIndex hM,
    satisfiesILFCDistinguishingIndex_implies_konig hM⟩

/-- **Theorem 4.2**: Over any transitive $\mathsf{ZF}$ model `M`, for any `k ≥ 2`, König's
infinity lemma, $\mathcal{C}$, $\mathcal{C}_k$, and the existence of chromatic numbers, chromatic
indices, distinguishing numbers, and distinguishing indices for all infinite locally finite
connected graphs in `M` are pairwise equivalent. -/
theorem theorem_4_2 (hM : M.IsZFModel) {k : ℕ} (hk : 2 ≤ k) :
    [ SatisfiesKonigRayChoice M,
      SatisfiesG1ChromaticNumber M,
      SatisfiesMinDegChromaticNumber M k,
      SatisfiesILFCChromaticNumber M,
      SatisfiesILFCChromaticIndex M,
      SatisfiesILFCDistinguishingNumber M,
      SatisfiesILFCDistinguishingIndex M ].TFAE :=
  List.tfae_of_forall (b := SatisfiesKonigRayChoice M) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact (satisfiesKonigRayChoice_iff_satisfiesG1ChromaticNumber hM).symm
    · exact (satisfiesKonigRayChoice_iff_satisfiesMinDegChromaticNumber hM hk).symm
    · exact (satisfiesKonigRayChoice_iff_satisfiesILFCChromaticNumber hM).symm
    · exact (satisfiesKonigRayChoice_iff_satisfiesILFCChromaticIndex hM).symm
    · exact (satisfiesKonigRayChoice_iff_satisfiesILFCDistinguishingNumber hM).symm
    · exact (satisfiesKonigRayChoice_iff_satisfiesILFCDistinguishingIndex hM).symm

/-- Pairwise equivalence bundle formulation of **Theorem 4.2** over a transitive $\mathsf{ZF}$
model `M`. -/
theorem theorem_4_2_iff (hM : M.IsZFModel) {k : ℕ} (hk : 2 ≤ k) :
    (SatisfiesKonigRayChoice M ↔ SatisfiesG1ChromaticNumber M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesMinDegChromaticNumber M k) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCChromaticNumber M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCChromaticIndex M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCDistinguishingNumber M) ∧
    (SatisfiesKonigRayChoice M ↔ SatisfiesILFCDistinguishingIndex M) :=
  ⟨(theorem_4_2 hM hk).out 1 2, (theorem_4_2 hM hk).out 1 3,
    (theorem_4_2 hM hk).out 1 4, (theorem_4_2 hM hk).out 1 5,
    (theorem_4_2 hM hk).out 1 6, (theorem_4_2 hM hk).out 1 7⟩

/-- Concrete model witness: `(Set.univ : ZFClass.{u})` is a transitive $\mathsf{ZF}$ model
satisfying König's infinity lemma, $\mathsf{AC}_{\mathrm{fin}}^\omega$, and all six proper and
distinguishing graph-coloring principles for every `2 ≤ k`. -/
theorem exists_isZFModel_satisfiesKonigRayChoice_and_coloring_principles {k : ℕ} (hk : 2 ≤ k) :
    ∃ M : ZFClass.{u}, M.IsZFModel ∧ SatisfiesCountableACFin M ∧ SatisfiesKonigRayChoice M ∧
      SatisfiesG1ChromaticNumber M ∧ SatisfiesMinDegChromaticNumber M k ∧
      SatisfiesILFCChromaticNumber M ∧ SatisfiesILFCChromaticIndex M ∧
      SatisfiesILFCDistinguishingNumber M ∧ SatisfiesILFCDistinguishingIndex M := by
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
  obtain ⟨h12, h13, h14, h15, h16, h17⟩ := theorem_4_2_iff hM hk
  exact ⟨Set.univ, hM, hcac, hK, h12.mp hK, h13.mp hK, h14.mp hK, h15.mp hK, h16.mp hK,
    h17.mp hK⟩

attribute [nolint defsWithUnderscore]
  h11Tp h11Tpp h11Verts h11Edges h11DegFormula h11PhiFormula

end Papers.arxiv_2309_06116
