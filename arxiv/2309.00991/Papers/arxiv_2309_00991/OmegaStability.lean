module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Stability.DefinableClosure
public import PaperLib.ModelTheory.Stability.Spectrum
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.QuantifierElimination
public import Papers.arxiv_2309_00991.TreeStability

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Algebraic Closure and $\omega$-Stability of $\mathcal{T}_\infty$
(`arXiv:2309.00991v1`, §3.1 Prop. 3.6)

Formalization of Proposition 3.6 in Section 3.1 of Darío García & Melissa
Robles, *"Pseudofiniteness and measurability of the everywhere infinite forest"*,
*J. Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under
standard Lean axioms.

## Main declarations

* `convClosure_subset_dcl_of_isAcyclic`: `convClosure G A ⊆ Language.dcl V A` in any acyclic graph
* `acl_eq_convClosure_T_infty`, `dcl_eq_convClosure_T_infty`:
  `acl(A) = dcl(A) = conv(A)` in every model of `T_infty`
* `acl_eq_convClosure_T_infty_dist`, `dcl_eq_convClosure_T_infty_dist`:
  `acl(A) = dcl(A) = conv(A)` in every model of `T_infty_dist`
* `isOmegaStable_T_infty`: `T_infty.IsOmegaStable`
* `isOmegaStable_T_infty_dist`: `T_infty_dist.IsOmegaStable`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.1, Proposition 3.6
  (`\label{acl-T-infty}`, `L798–808`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal

/-! ## $\mathrm{acl} = \mathrm{dcl} = \mathrm{conv}$ in Models of $\mathcal{T}_\infty$ -/

private lemma edist_eq_coe_dist' {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : G.edist a b = (G.dist a b : ℕ∞) :=
  (exists_walk_of_edist_ne_top hab.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm

private lemma dist_eq_add_of_edist_eq_add' {V : Type*} {G : SimpleGraph V} {u v w x y z : V}
    (huv : G.edist u v < ⊤) (h : G.edist u v = G.edist w x + G.edist y z) :
    G.edist w x < ⊤ ∧ G.edist y z < ⊤ ∧ G.dist u v = G.dist w x + G.dist y z := by
  have hwx : G.edist w x < ⊤ := lt_of_le_of_lt le_self_add (h.symm.trans_lt huv)
  have hyz : G.edist y z < ⊤ := lt_of_le_of_lt le_add_self (h.symm.trans_lt huv)
  rw [edist_eq_coe_dist' huv, edist_eq_coe_dist' hwx, edist_eq_coe_dist' hyz] at h
  exact ⟨hwx, hyz, Nat.cast_injective (by push_cast at h ⊢; exact h)⟩

private lemma first_step_unique_in_pathSet' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c y w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c y) (hw₂ : w₂ ∈ pathSet G c y) : w₁ = w₂ := by
  have hy : G.edist c y < ⊤ := edist_lt_top_of_mem_pathSet hw₁
  have h1 : 1 ≤ G.dist c y := Nat.cast_le.mp (by
    obtain ⟨p, _, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
    have hcy : G.edist c y = G.dist c y := p.reachable.coe_dist_eq_edist.symm
    rw [← hcy, Nat.cast_one, ← edist_eq_one_iff_adj.mpr ha₁]
    exact le_self_add.trans (pathSet_split_of_mem hG hw₁).1.le)
  obtain ⟨p, _, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
  have hcy : G.edist c y = G.dist c y := p.reachable.coe_dist_eq_edist.symm
  exact (existsUnique_mem_pathSet_edist hG hcy h1).1.unique
    ⟨hw₁, edist_eq_one_iff_adj.mpr ha₁⟩ ⟨hw₂, edist_eq_one_iff_adj.mpr ha₂⟩

private lemma formula_of_definable₁_finset_omega {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {D : Set M} (hD : A.Definable₁ L D) :
    ∃ (n : ℕ) (u : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)),
      (∀ i : Fin n, u i ∈ A) ∧ ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim u (fun _ ↦ y)) := by
  obtain ⟨A₀, hA₀_sub, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hD₀
  let e : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
  refine ⟨A₀.card, fun i ↦ (e.symm i).1, φ₀.relabel (Sum.map ⇑e id),
    fun i ↦ hA₀_sub (e.symm i).2, fun y ↦ ?_⟩
  have hmem : y ∈ D ↔
      (fun _ : Fin 1 ↦ y) ∈ {v : Fin 1 → M | φ₀.Realize (Sum.elim Subtype.val v)} := by
    rw [← hφ₀]
    rfl
  rw [hmem, Set.mem_ofPred_eq, Formula.realize_relabel]
  refine Eq.to_iff (congrArg φ₀.Realize (funext fun p ↦ match p with
    | .inl a => congrArg Subtype.val (e.symm_apply_apply a).symm
    | .inr i => by simp [Subsingleton.elim i 0]))

/-- In any acyclic graph `G`, `convClosure G A ⊆ Language.dcl V A` in `Language.graph`. -/
theorem convClosure_subset_dcl_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (A : Set V) : convClosure G A ⊆ @Language.dcl Language.graph V G.structure A := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  intro b hb
  rw [Language.mem_dcl_iff, definable₁_graph_iff_definable₁_distLang]
  obtain ⟨a₁, ha₁, a₂, ha₂, hbp⟩ := mem_convClosure_iff.mp hb
  have hd : G.edist a₁ a₂ < ⊤ := edist_lt_top_of_mem_pathSet hbp
  obtain ⟨ha₁b, hba₂, _⟩ := dist_eq_add_of_edist_eq_add' hd (pathSet_split_of_mem hG hbp).1.symm
  let k₁ : ℕ := G.dist a₁ b
  let k₂ : ℕ := G.dist b a₂
  let A₀ : Finset V := by
    classical
    exact {a₁, a₂}
  have hA₀_sub : (A₀ : Set V) ⊆ A := by
    intro x hx
    simp only [A₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    exact hx.elim (· ▸ ha₁) (· ▸ ha₂)
  refine Set.definable_iff_finitely_definable.mpr ⟨A₀, hA₀_sub, ?_⟩
  rw [Set.definable_iff_exists_formula_sum]
  let ha₁_mem : a₁ ∈ (A₀ : Set V) := by simp [A₀]
  let ha₂_mem : a₂ ∈ (A₀ : Set V) := by simp [A₀]
  refine ⟨distAtomFormula k₁ (.var (.inl ⟨a₁, ha₁_mem⟩)) (.var (.inr 0)) ⊓
    distAtomFormula k₂ (.var (.inr 0)) (.var (.inl ⟨a₂, ha₂_mem⟩)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_inf,
    realize_distAtomFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  change (v 0 ∈ ({b} : Set V)) ↔ G.edist a₁ (v 0) = k₁ ∧ G.edist (v 0) a₂ = k₂
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨edist_eq_coe_dist' ha₁b, edist_eq_coe_dist' hba₂⟩
  · rintro ⟨hv₁, hv₂⟩
    have hsum : G.edist a₁ (v 0) + G.edist (v 0) a₂ = G.edist a₁ a₂ := by
      rw [hv₁, hv₂, edist_eq_coe_dist' hd, ← Nat.cast_add]
      exact congrArg Nat.cast
        (dist_eq_add_of_edist_eq_add' hd (pathSet_split_of_mem hG hbp).1.symm).2.2.symm
    have hvp := (mem_pathSet_iff_edist_add_eq hG hd).mpr hsum
    have hk₁_le : k₁ ≤ G.dist a₁ a₂ := by
      rw [← ENat.natCast_le_natCast]
      calc (k₁ : ℕ∞) = G.edist a₁ b := (edist_eq_coe_dist' ha₁b).symm
        _ ≤ G.edist a₁ b + G.edist b a₂ := le_self_add
        _ = G.edist a₁ a₂ := (pathSet_split_of_mem hG hbp).1
        _ = G.dist a₁ a₂ := edist_eq_coe_dist' hd
    exact (existsUnique_mem_pathSet_edist hG (edist_eq_coe_dist' hd) hk₁_le).1.unique
      ⟨hvp, hv₁⟩ ⟨hbp, edist_eq_coe_dist' ha₁b⟩

private lemma infinite_avoidBranchSphere_of_T_infty {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hinf : ∀ v : V, (G.neighborSet v).Infinite)
    {c : V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {C : Set V} (hC : C.Finite) :
    (G.avoidBranchSphere c ℓ C).Infinite := by
  let S₀ := G.neighborSet c \ C
  have hS₀_inf : S₀.Infinite := (hinf c).sdiff hC
  have hex : ∀ w ∈ S₀, ∃ b : V, b ∈ G.avoidBranchSphere w (ℓ - 1) (insert c C) := fun w _ ↦
    nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf (hC.insert c) w (ℓ - 1)
  choose f hf using hex
  have hsub : ∀ w (hw : w ∈ S₀), f w hw ∈ G.avoidBranchSphere c ℓ C ∧
      w ∈ pathSet G c (f w hw) := fun w hw ↦ by
    obtain ⟨p, hp, hplen, hp_avoid⟩ := (mem_avoidBranchSphere_iff_of_isAcyclic hG).mp (hf w hw)
    have hcw : c ∉ p.support := fun hmem ↦
      hw.1.ne (hp_avoid c hmem (Set.mem_insert _ _))
    have hadj : G.Adj c w := hw.1
    have hp' : (Walk.cons hadj p).IsPath := hp.cons hcw
    have hplen' : (Walk.cons hadj p).length = ℓ := by rw [Walk.length_cons, hplen]; omega
    refine ⟨(mem_avoidBranchSphere_iff_of_isAcyclic hG).mpr ⟨Walk.cons hadj p, hp', hplen', ?_⟩,
      mem_pathSet_iff.mpr ⟨Walk.cons hadj p, hp', by simp⟩⟩
    intro v hv hvC
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvp
    · rfl
    · exact absurd ((hp_avoid v hvp (Set.mem_insert_of_mem c hvC)) ▸ hvC) hw.2
  let g : ↥S₀ → V := fun w ↦ f w.1 w.2
  have hg_inj : Function.Injective g := fun w₁ w₂ heq ↦ by
    have h1 := (hsub w₁.1 w₁.2).2
    have h2 := (hsub w₂.1 w₂.2).2
    rw [show f w₂.1 w₂.2 = f w₁.1 w₁.2 from heq.symm] at h2
    exact Subtype.ext (first_step_unique_in_pathSet' hG w₁.2.1 w₂.2.1 h1 h2)
  have : Infinite ↥S₀ := hS₀_inf.to_subtype
  exact (Set.infinite_range_of_injective hg_inj).mono <| by
    rintro x ⟨w, hwx⟩
    exact hwx ▸ (hsub w.1 w.2).1

/-- **Proposition 3.6 (`acl = conv`, `Language.graph`)**: in every model of `T_infty`,
algebraic closure equals convex closure (`acl(A) = conv(A)`). -/
theorem acl_eq_convClosure_T_infty {V : Type*} (G : SimpleGraph V)
    [hM : @Theory.Model Language.graph V G.structure T_infty] (A : Set V) :
    @Language.acl Language.graph V G.structure A = convClosure G A := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  refine Subset.antisymm (fun b hb ↦ ?_)
    ((convClosure_subset_dcl_of_isAcyclic hG A).trans (Language.dcl_subset_acl A))
  rw [Language.mem_acl_iff] at hb
  obtain ⟨D, hD_def, hD_fin, hb_mem⟩ := hb
  by_contra hb_not
  have hD_dist : @Set.Definable₁ V A distLang (distStructure G) D :=
    (definable₁_graph_iff_definable₁_distLang G A D).mp hD_def
  obtain ⟨n, u, φ, huA, hφ⟩ := formula_of_definable₁_finset_omega hD_dist
  obtain ⟨ψ, hψ, hiff⟩ := qe_T_infty_dist.exists_isQF φ
  have hMd : @Theory.Model distLang V (distStructure G) T_infty_dist :=
    (distStructure_models_T_infty_dist_iff G).mpr hM
  have hreal : ∀ z : V, φ.Realize (Sum.elim u (fun _ ↦ z)) ↔
      @BoundedFormula.Realize distLang V (distStructure G) (Fin n ⊕ Fin 1) 0 ψ
        (Sum.elim u (fun _ ↦ z)) default := fun z ↦
    BoundedFormula.realize_iff.mp
      (@Theory.ModelsBoundedFormula.realize_boundedFormula distLang T_infty_dist _ 0 _ hiff
        V (distStructure G) hMd ⟨b⟩ (Sum.elim u (fun _ ↦ z)) default)
  let C : Set V := convClosure G (Set.range u)
  have hC_sub : C ⊆ convClosure G A := convClosure_mono (Set.range_subset_iff.mpr huA)
  have hb_not_C : b ∉ C := fun hbc ↦ hb_not (hC_sub hbc)
  by_cases hconn : ∃ i : Fin n, G.edist b (u i) < ⊤
  · obtain ⟨i₀, hi₀⟩ := hconn
    have hlt_to : G.edistToSet b C < ⊤ :=
      lt_of_le_of_lt (G.edistToSet_le_of_mem (subset_convClosure G _ ⟨i₀, rfl⟩)) hi₀
    obtain ⟨c, ⟨hc_C, hmin⟩, _⟩ :=
      existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG _) hlt_to
    have hbc_lt : G.edist b c < ⊤ := hmin ▸ hlt_to
    set ℓ : ℕ := G.dist b c
    have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ hb_not_C <| by
      rwa [edist_eq_zero_iff.mp ((edist_eq_coe_dist' hbc_lt).trans (by
        change (ℓ : ℕ∞) = 0; rw [h0]; rfl))]
    have hC_fin : C.Finite := finite_convClosure hG (Set.finite_range u)
    have hsph_inf : (G.avoidBranchSphere c ℓ C).Infinite :=
      infinite_avoidBranchSphere_of_T_infty hG hinf hℓ_pos hC_fin
    have hinter_b : pathSet G b c ∩ C = {c} :=
      pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc_C hmin hlt_to
    have hadd_b := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG _) hc_C
      hbc_lt hinter_b
    have hsub : G.avoidBranchSphere c ℓ C ⊆ D := fun z hz ↦ by
      obtain ⟨hzc, hinter_z⟩ :=
        (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc_C ℓ).mpr hz
      have hadd_z := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG _) hc_C
        (hzc ▸ ENat.natCast_lt_top ℓ) hinter_z
      have hed : ∀ x₁ x₂ : Fin n ⊕ Fin 1,
          G.edist (Sum.elim u (fun _ ↦ b) x₁) (Sum.elim u (fun _ ↦ b) x₂) =
            G.edist (Sum.elim u (fun _ ↦ z) x₁) (Sum.elim u (fun _ ↦ z) x₂) := by
        have hbz (i : Fin n) : G.edist b (u i) = G.edist z (u i) := by
          rw [hadd_b (u i) (subset_convClosure G _ ⟨i, rfl⟩),
            hadd_z (u i) (subset_convClosure G _ ⟨i, rfl⟩), edist_eq_coe_dist' hbc_lt, hzc]
        rintro (i | _) (j | _)
        · rfl
        · dsimp only [Sum.elim_inl, Sum.elim_inr]
          rw [@SimpleGraph.edist_comm _ G (u i) b, @SimpleGraph.edist_comm _ G (u i) z]
          exact hbz i
        · exact hbz j
        · simp
      rw [hφ z, hreal z]
      refine (realize_qf_distLang_congr_of_edist_eq G G ψ hψ ?_).mp
        ((hreal b).mp ((hφ b).mp hb_mem))
      rintro (x₁ | f₁) (x₂ | f₂)
      · exact hed x₁ x₂
      · exact Fin.elim0 f₂
      · exact Fin.elim0 f₁
      · exact Fin.elim0 f₁
    exact hsph_inf (hD_fin.subset hsub)
  · push Not at hconn
    have htop : ∀ i : Fin n, G.edist b (u i) = ⊤ := fun i ↦ eq_top_iff.mpr (hconn i)
    have hsub : G.neighborSet b ⊆ D := fun z hz ↦ by
      have hz_top : ∀ i : Fin n, G.edist z (u i) = ⊤ := fun i ↦ by
        by_contra hne
        have hlt : G.edist z (u i) < ⊤ := lt_top_iff_ne_top.mpr hne
        have htri : G.edist b (u i) ≤ G.edist b z + G.edist z (u i) := G.edist_triangle
        rw [edist_eq_one_iff_adj.mpr hz] at htri
        have hlt' : G.edist b (u i) < ⊤ :=
          lt_of_le_of_lt htri (ENat.add_lt_top.mpr ⟨ENat.one_lt_top, hlt⟩)
        exact hlt'.ne (htop i)
      have hed : ∀ x₁ x₂ : Fin n ⊕ Fin 1,
          G.edist (Sum.elim u (fun _ ↦ b) x₁) (Sum.elim u (fun _ ↦ b) x₂) =
            G.edist (Sum.elim u (fun _ ↦ z) x₁) (Sum.elim u (fun _ ↦ z) x₂) := by
        rintro (i | _) (j | _)
        · rfl
        · dsimp only [Sum.elim_inl, Sum.elim_inr]
          rw [@SimpleGraph.edist_comm _ G (u i) b, @SimpleGraph.edist_comm _ G (u i) z,
            htop i, hz_top i]
        · dsimp only [Sum.elim_inr, Sum.elim_inl]
          rw [htop j, hz_top j]
        · simp
      rw [hφ z, hreal z]
      refine (realize_qf_distLang_congr_of_edist_eq G G ψ hψ ?_).mp
        ((hreal b).mp ((hφ b).mp hb_mem))
      rintro (x₁ | f₁) (x₂ | f₂)
      · exact hed x₁ x₂
      · exact Fin.elim0 f₂
      · exact Fin.elim0 f₁
      · exact Fin.elim0 f₁
    exact (hinf b) (hD_fin.subset hsub)

/-- **Proposition 3.6 (`dcl = conv`, `Language.graph`)**: in every model of `T_infty`,
definable closure equals convex closure (`dcl(A) = conv(A)`). -/
theorem dcl_eq_convClosure_T_infty {V : Type*} (G : SimpleGraph V)
    [hM : @Theory.Model Language.graph V G.structure T_infty] (A : Set V) :
    @Language.dcl Language.graph V G.structure A = convClosure G A := by
  let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  exact Subset.antisymm
    ((Language.dcl_subset_acl A).trans (acl_eq_convClosure_T_infty G A).le)
    (convClosure_subset_dcl_of_isAcyclic hG A)

/-- **Proposition 3.6 (`acl = conv`, `distLang`)**: in every model of `T_infty_dist`,
algebraic closure equals convex closure (`acl(A) = conv(A)`). -/
theorem acl_eq_convClosure_T_infty_dist {V : Type*} (G : SimpleGraph V)
    [hM : @Theory.Model distLang V (distStructure G) T_infty_dist] (A : Set V) :
    @Language.acl distLang V (distStructure G) A = convClosure G A := by
  have _ : @Theory.Model Language.graph V G.structure T_infty :=
    (distStructure_models_T_infty_dist_iff G).mp hM
  rw [← acl_graph_eq_acl_distLang]
  exact acl_eq_convClosure_T_infty G A

/-- **Proposition 3.6 (`dcl = conv`, `distLang`)**: in every model of `T_infty_dist`,
definable closure equals convex closure (`dcl(A) = conv(A)`). -/
theorem dcl_eq_convClosure_T_infty_dist {V : Type*} (G : SimpleGraph V)
    [hM : @Theory.Model distLang V (distStructure G) T_infty_dist] (A : Set V) :
    @Language.dcl distLang V (distStructure G) A = convClosure G A := by
  have _ : @Theory.Model Language.graph V G.structure T_infty :=
    (distStructure_models_T_infty_dist_iff G).mp hM
  rw [← dcl_graph_eq_dcl_distLang]
  exact dcl_eq_convClosure_T_infty G A

/-! ## $\omega$-Stability of $\mathcal{T}_\infty$ (Proposition 3.6) -/

private lemma card_completeType_le_of_edist_bridge {M : Type} (G_M : SimpleGraph M)
    (hG_M : G_M.IsAcyclic) (A : Set M) (T_type : Type)
    (V : T_type → Type) (H : ∀ t, SimpleGraph (V t)) (hH : ∀ t, (H t).IsAcyclic)
    (g : ∀ t, ↥A → V t) (b : ∀ t, V t)
    (hed_A : ∀ t (a₁ a₂ : ↥A), (H t).edist (g t a₁) (g t a₂) = G_M.edist a₁.1 a₂.1)
    (hc_eq : ∀ t (a₁ a₂ a : ↥A) (r₁ r₂ : ℕ) (c_M : M) (c_t : V t),
      G_M.edist a₁.1 c_M = r₁ → G_M.edist c_M a₂.1 = r₂ →
      G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞) →
      (H t).edist (g t a₁) c_t = r₁ → (H t).edist c_t (g t a₂) = r₂ →
      (H t).edist c_t (g t a) = G_M.edist c_M a)
    (heq_type : ∀ t₁ t₂,
      (∀ a : ↥A, (H t₁).edist (b t₁) (g t₁ a) = (H t₂).edist (b t₂) (g t₂ a)) → t₁ = t₂) :
    #T_type ≤ #(Option (↥A × ↥A × ℕ × ℕ)) := by
  classical
  let encode : T_type → Option (↥A × ↥A × ℕ × ℕ) := fun t ↦
    if h : ∃ a : ↥A, (H t).edist (b t) (g t a) < ⊤ then
      let a₀ := Classical.choose h
      let hlt_to : (H t).edistToSet (b t) (convClosure (H t) (Set.range (g t))) < ⊤ :=
        lt_of_le_of_lt ((H t).edistToSet_le_of_mem (subset_convClosure (H t) _ ⟨a₀, rfl⟩))
          (Classical.choose_spec h)
      let hc_ex := existsUnique_edist_eq_edistToSet_of_convClosure_eq (hH t)
        (convClosure_idem (hH t) _) hlt_to
      let c := Classical.choose hc_ex
      let hc_conv : c ∈ convClosure (H t) (Set.range (g t)) := (Classical.choose_spec hc_ex).1.1
      let hpair := mem_convClosure_iff.mp hc_conv
      let x₁ := Classical.choose hpair
      let ha₁ : ∃ a₁ : ↥A, g t a₁ = x₁ := (Classical.choose_spec hpair).1
      let a₁ := Classical.choose ha₁
      let hpair₂ := (Classical.choose_spec hpair).2
      let x₂ := Classical.choose hpair₂
      let ha₂ : ∃ a₂ : ↥A, g t a₂ = x₂ := (Classical.choose_spec hpair₂).1
      let a₂ := Classical.choose ha₂
      some (a₁, a₂, (H t).dist (g t a₁) c, (H t).dist (b t) c)
    else
      none
  refine Cardinal.mk_le_of_injective (f := encode) fun t₁ t₂ h₁₂ ↦ ?_
  apply heq_type
  by_cases h1 : ∃ a : ↥A, (H t₁).edist (b t₁) (g t₁ a) < ⊤ <;>
    by_cases h2 : ∃ a : ↥A, (H t₂).edist (b t₂) (g t₂ a) < ⊤
  · have h_spec := fun t (ht : ∃ a : ↥A, (H t).edist (b t) (g t a) < ⊤) ↦ by
      let a₀ := Classical.choose ht
      let hlt_to : (H t).edistToSet (b t) (convClosure (H t) (Set.range (g t))) < ⊤ :=
        lt_of_le_of_lt ((H t).edistToSet_le_of_mem (subset_convClosure (H t) _ ⟨a₀, rfl⟩))
          (Classical.choose_spec ht)
      let hc_ex := existsUnique_edist_eq_edistToSet_of_convClosure_eq (hH t)
        (convClosure_idem (hH t) _) hlt_to
      let c := Classical.choose hc_ex
      let hc_spec := (Classical.choose_spec hc_ex).1
      let hpair := mem_convClosure_iff.mp hc_spec.1
      let x₁ := Classical.choose hpair
      let ha₁ : ∃ a₁ : ↥A, g t a₁ = x₁ := (Classical.choose_spec hpair).1
      let a₁ := Classical.choose ha₁
      let hpair₂ := (Classical.choose_spec hpair).2
      let x₂ := Classical.choose hpair₂
      let ha₂ : ∃ a₂ : ↥A, g t a₂ = x₂ := (Classical.choose_spec hpair₂).1
      let a₂ := Classical.choose ha₂
      have hc_p : c ∈ pathSet (H t) (g t a₁) (g t a₂) := by
        rw [Classical.choose_spec ha₁, Classical.choose_spec ha₂]
        exact (Classical.choose_spec hpair₂).2
      exact (⟨c, a₁, a₂, hc_spec.1, hc_spec.2, hlt_to, hc_p, by
        dsimp only [encode]; split_ifs; rfl⟩ :
        ∃ (c : V t) (a₁ a₂ : ↥A),
          c ∈ convClosure (H t) (Set.range (g t)) ∧
          (H t).edistToSet (b t) (convClosure (H t) (Set.range (g t))) = (H t).edist (b t) c ∧
          (H t).edistToSet (b t) (convClosure (H t) (Set.range (g t))) < ⊤ ∧
          c ∈ pathSet (H t) (g t a₁) (g t a₂) ∧
          encode t = some (a₁, a₂, (H t).dist (g t a₁) c, (H t).dist (b t) c))
    obtain ⟨c₁, a₁, a₂, hc₁_conv, hc₁_min, hlt₁, hc₁_p, henc₁⟩ := h_spec t₁ h1
    obtain ⟨c₂, a₁', a₂', hc₂_conv, hc₂_min, hlt₂, hc₂_p, henc₂⟩ := h_spec t₂ h2
    have hopt := Option.some.inj (henc₁.symm.trans (h₁₂.trans henc₂))
    have ha₁_eq : a₁ = a₁' := congrArg Prod.fst hopt
    have ha₂_eq : a₂ = a₂' := congrArg (fun p ↦ p.2.1) hopt
    have hr₁_eq : (H t₁).dist (g t₁ a₁) c₁ = (H t₂).dist (g t₂ a₁') c₂ :=
      congrArg (fun p ↦ p.2.2.1) hopt
    have hℓ_eq : (H t₁).dist (b t₁) c₁ = (H t₂).dist (b t₂) c₂ :=
      congrArg (fun p ↦ p.2.2.2) hopt
    subst ha₁_eq ha₂_eq
    set r₁ := (H t₁).dist (g t₁ a₁) c₁
    set ℓ := (H t₁).dist (b t₁) c₁
    have hd_lt : (H t₁).edist (g t₁ a₁) (g t₁ a₂) < ⊤ := edist_lt_top_of_mem_pathSet hc₁_p
    have hd_M_lt : G_M.edist a₁.1 a₂.1 < ⊤ := by rwa [← hed_A t₁ a₁ a₂]
    set d₁₂ := G_M.dist a₁.1 a₂.1
    have hd_M_eq : G_M.edist a₁.1 a₂.1 = d₁₂ := edist_eq_coe_dist' hd_M_lt
    have hs₁ := dist_eq_add_of_edist_eq_add' hd_lt (pathSet_split_of_mem (hH t₁) hc₁_p).1.symm
    have hd₁_eq : (H t₁).dist (g t₁ a₁) (g t₁ a₂) = d₁₂ := by
      have h' : ((H t₁).dist (g t₁ a₁) (g t₁ a₂) : ℕ∞) = (d₁₂ : ℕ∞) := by
        rw [← edist_eq_coe_dist' hd_lt, hed_A t₁ a₁ a₂, hd_M_eq]
      exact Nat.cast_injective h'
    have hr₁_le : r₁ ≤ d₁₂ := by omega
    set r₂ := d₁₂ - r₁
    have hsum_eq : G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞) := by
      rw [hd_M_eq]; exact congrArg Nat.cast (by omega)
    obtain ⟨⟨c_M, ⟨_, hcM_r₁⟩, _⟩, hcM_r₂⟩ := existsUnique_mem_pathSet_edist hG_M hd_M_eq hr₁_le
    have hcM_r₂' : G_M.edist c_M a₂.1 = r₂ := by
      simpa [r₂] using hcM_r₂ c_M ‹_› hcM_r₁
    have hc₁_r₁ : (H t₁).edist (g t₁ a₁) c₁ = r₁ := edist_eq_coe_dist' hs₁.1
    have hc₁_r₂ : (H t₁).edist c₁ (g t₁ a₂) = r₂ := by
      rw [edist_eq_coe_dist' hs₁.2.1]; exact congrArg Nat.cast (by omega)
    have hd₂_lt : (H t₂).edist (g t₂ a₁) (g t₂ a₂) < ⊤ := by
      rw [hed_A t₂ a₁ a₂]; exact hd_M_lt
    have hs₂ := dist_eq_add_of_edist_eq_add' hd₂_lt (pathSet_split_of_mem (hH t₂) hc₂_p).1.symm
    have hd₂_eq : (H t₂).dist (g t₂ a₁) (g t₂ a₂) = d₁₂ := by
      have h' : ((H t₂).dist (g t₂ a₁) (g t₂ a₂) : ℕ∞) = (d₁₂ : ℕ∞) := by
        rw [← edist_eq_coe_dist' hd₂_lt, hed_A t₂ a₁ a₂, hd_M_eq]
      exact Nat.cast_injective h'
    have hc₂_r₁ : (H t₂).edist (g t₂ a₁) c₂ = r₁ := by
      rw [edist_eq_coe_dist' hs₂.1, hr₁_eq]
    have hc₂_r₂ : (H t₂).edist c₂ (g t₂ a₂) = r₂ := by
      rw [edist_eq_coe_dist' hs₂.2.1]; exact congrArg Nat.cast (by omega)
    have hb₁_c₁ : (H t₁).edist (b t₁) c₁ = ℓ := edist_eq_coe_dist' (hc₁_min ▸ hlt₁)
    have hb₂_c₂ : (H t₂).edist (b t₂) c₂ = ℓ := by
      rw [edist_eq_coe_dist' (hc₂_min ▸ hlt₂), hℓ_eq]
    have hadd₁ := edist_eq_add_of_pathSet_inter_eq_singleton (hH t₁) (convClosure_idem (hH t₁) _)
      hc₁_conv (hc₁_min ▸ hlt₁) (pathSet_inter_eq_singleton_of_edist_eq_edistToSet (hH t₁)
        hc₁_conv hc₁_min hlt₁)
    have hadd₂ := edist_eq_add_of_pathSet_inter_eq_singleton (hH t₂) (convClosure_idem (hH t₂) _)
      hc₂_conv (hc₂_min ▸ hlt₂) (pathSet_inter_eq_singleton_of_edist_eq_edistToSet (hH t₂)
        hc₂_conv hc₂_min hlt₂)
    intro a
    rw [hadd₁ (g t₁ a) (subset_convClosure (H t₁) _ ⟨a, rfl⟩),
      hadd₂ (g t₂ a) (subset_convClosure (H t₂) _ ⟨a, rfl⟩), hb₁_c₁, hb₂_c₂,
      hc_eq t₁ a₁ a₂ a r₁ r₂ c_M c₁ hcM_r₁ hcM_r₂' hsum_eq hc₁_r₁ hc₁_r₂,
      hc_eq t₂ a₁ a₂ a r₁ r₂ c_M c₂ hcM_r₁ hcM_r₂' hsum_eq hc₂_r₁ hc₂_r₂]
  · exfalso
    have henc₁ : encode t₁ ≠ none := by dsimp only [encode]; split_ifs; simp
    have henc₂ : encode t₂ = none := by dsimp only [encode]; split_ifs; rfl
    exact henc₁ (h₁₂.trans henc₂)
  · exfalso
    have henc₁ : encode t₁ = none := by dsimp only [encode]; split_ifs; rfl
    have henc₂ : encode t₂ ≠ none := by dsimp only [encode]; split_ifs; simp
    exact henc₂ (h₁₂.symm.trans henc₁)
  · intro a
    have ht1 : (H t₁).edist (b t₁) (g t₁ a) = ⊤ :=
      by_contra fun hne ↦ h1 ⟨a, lt_top_iff_ne_top.mpr hne⟩
    have ht2 : (H t₂).edist (b t₂) (g t₂ a) = ⊤ :=
      by_contra fun hne ↦ h2 ⟨a, lt_top_iff_ne_top.mpr hne⟩
    exact ht1.trans ht2.symm

private lemma enat_eq_of_forall_eq_natCast {x y : ℕ∞} (h : ∀ k : ℕ, x = k ↔ y = k) : x = y := by
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hx
  · by_contra hne
    obtain ⟨k, hk⟩ :=
      ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp (lt_of_le_of_ne le_top (Ne.symm hne)))
    have hkx := (h k).mpr hk.symm
    simp at hkx
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hx.ne
    exact hk.symm.trans ((h k).mp hk.symm).symm

private lemma restrictFreeVar_constFormula {L : Language.{0, 0}} {M : Type}
    {A : Set M} (φ : (L[[A]]).Formula (Fin 1)) :
    ∃ (n : ℕ) (u : Fin n → ↥A) (φ₀ : L.Formula (Fin n ⊕ Fin 1)),
      ∀ (N : Type) [L.Structure N] [(L[[A]]).Structure N]
        [(L.lhomWithConstants A).IsExpansionOn N] (x : N),
        φ.Realize (fun _ ↦ x) ↔
          φ₀.Realize (Sum.elim (fun i ↦ (L.con (u i) : N)) (fun _ ↦ x)) := by
  classical
  let φ' : L.Formula (↥A ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv φ
  let S : Finset ↥A := φ'.freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
  let e : ↥S ≃ Fin S.card := S.equivFin
  let idx : ↥φ'.freeVarFinset → Fin S.card ⊕ Fin 1 := fun z ↦
    match z with
    | ⟨.inl a, ha⟩ => .inl (e ⟨a, Finset.mem_biUnion.mpr
        ⟨.inl a, ha, Finset.mem_singleton_self a⟩⟩)
    | ⟨.inr i, _⟩ => .inr i
  let φ₀ : L.Formula (Fin S.card ⊕ Fin 1) := φ'.restrictFreeVar idx
  refine ⟨S.card, fun i ↦ (e.symm i).1, φ₀, fun N _ _ _ x ↦ ?_⟩
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
  change φ'.Realize (Sum.elim (fun a : ↥A ↦ (L.con a : N)) (fun _ ↦ x)) ↔
    φ₀.Realize (Sum.elim (fun i ↦ (L.con (e.symm i).1 : N)) (fun _ ↦ x))
  dsimp only [φ₀, Formula.Realize]
  refine (BoundedFormula.realize_restrictFreeVar (φ := φ') (f := idx)
    (v := Sum.elim (fun i ↦ (L.con (e.symm i).1 : N)) (fun _ ↦ x))
    (xs := (default : Fin 0 → N))
    (Sum.elim (fun a : ↥A ↦ (L.con a : N)) (fun _ ↦ x)) fun z ↦ ?_).symm
  rcases z with ⟨a | i, ha⟩
  · dsimp only [idx, Sum.elim_inl]
    rw [e.symm_apply_apply]
  · simp [idx]

private lemma realize_constGraphDistSent {M : Type} (G_M : SimpleGraph M)
    [Language.graph.Structure M] (hGM : G_M.structure = ‹_›) (A : Set M)
    (k : ℕ) (a₁ a₂ : ↥A)
    (N : Type) [S_N : (Language.graph[[A]]).Structure N]
    (hmod : N ⊨ (Language.graph[[A]]).completeTheory M)
    (H : SimpleGraph N) (hHN : H.structure = (Language.graph.lhomWithConstants A).reduct N) :
    H.edist (Language.graph.con a₁ : N) (Language.graph.con a₂ : N) = k ↔
      G_M.edist a₁.1 a₂.1 = k := by
  let σ : (Language.graph[[A]]).Sentence := BoundedFormula.constantsVarsEquiv.symm
    ((graphDistFormula k a₁ a₂).relabel Sum.inl)
  have hreal_ctx : ∀ (K : Type) [SK : (Language.graph[[A]]).Structure K] (HK : SimpleGraph K)
      (hHK : HK.structure = (Language.graph.lhomWithConstants A).reduct K)
      (g : ↥A → K) (hg : ∀ a : ↥A, (Language.graph.con a : K) = g a),
      K ⊨ σ ↔ HK.edist (g a₁) (g a₂) = k := fun K SK HK hHK g hg ↦ by
    let _ : Language.graph.Structure K := (Language.graph.lhomWithConstants A).reduct K
    have _ : (Language.graph.lhomWithConstants A).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [σ]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    have hsum : (Sum.elim (fun a : ↥A ↦ (Language.graph.con a : K)) (default : Empty → K) ∘
        Sum.inl) = g := by ext a; exact hg a
    have hcongr : ∀ {S₁ S₂ : Language.graph.Structure K}, S₁ = S₂ →
        (@Formula.Realize Language.graph K S₁ _ (graphDistFormula k a₁ a₂) g ↔
          @Formula.Realize Language.graph K S₂ _ (graphDistFormula k a₁ a₂) g) := by
      rintro _ _ rfl; rfl
    rw [hsum, hcongr hHK.symm, realize_graphDistFormula_iff_edist_eq HK k a₁ a₂ g]
  have hM_iff := hreal_ctx M G_M hGM Subtype.val fun _ ↦ rfl
  have hN_iff := hreal_ctx N H hHN (fun a : ↥A ↦ (Language.graph.con a : N)) fun _ ↦ rfl
  rw [← hM_iff, ← hN_iff]
  exact ⟨fun hN ↦ by_contra fun hnot ↦
    (Sentence.realize_not N).mp (hmod.realize_of_mem σ.not ((Sentence.realize_not M).mpr hnot)) hN,
    fun hM ↦ hmod.realize_of_mem σ hM⟩

private lemma realize_constGraphMidDistSent {M : Type} (G_M : SimpleGraph M)
    (hGM_acyc : G_M.IsAcyclic)
    [Language.graph.Structure M] (hGM : G_M.structure = ‹_›) (A : Set M)
    (a₁ a₂ a : ↥A) (r₁ r₂ k : ℕ) (c_M : M)
    (hcM₁ : G_M.edist a₁.1 c_M = r₁) (hcM₂ : G_M.edist c_M a₂.1 = r₂)
    (hsum : G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞))
    (N : Type) [S_N : (Language.graph[[A]]).Structure N]
    (hmod : N ⊨ (Language.graph[[A]]).completeTheory M)
    (H : SimpleGraph N) (hH_acyc : H.IsAcyclic)
    (hHN : H.structure = (Language.graph.lhomWithConstants A).reduct N)
    (c_N : N) (hcN₁ : H.edist (Language.graph.con a₁ : N) c_N = r₁)
    (hcN₂ : H.edist c_N (Language.graph.con a₂ : N) = r₂) :
    H.edist c_N (Language.graph.con a : N) = k ↔ G_M.edist c_M a.1 = k := by
  let ξ : Language.graph.Formula (↥A ⊕ Unit) :=
    graphDistFormula r₁ (.inl a₁) (.inr ()) ⊓
      graphDistFormula r₂ (.inr ()) (.inl a₂) ⊓
      graphDistFormula k (.inr ()) (.inl a)
  let σ : (Language.graph[[A]]).Sentence := BoundedFormula.constantsVarsEquiv.symm
    ((Formula.iExs Unit ξ).relabel Sum.inl)
  have hreal_ctx : ∀ (K : Type) [SK : (Language.graph[[A]]).Structure K] (HK : SimpleGraph K)
      (hHK : HK.structure = (Language.graph.lhomWithConstants A).reduct K)
      (g : ↥A → K) (hg : ∀ x : ↥A, (Language.graph.con x : K) = g x),
      K ⊨ σ ↔ ∃ y : K, HK.edist (g a₁) y = r₁ ∧ HK.edist y (g a₂) = r₂ ∧
        HK.edist y (g a) = k := fun K SK HK hHK g hg ↦ by
    let _ : Language.graph.Structure K := (Language.graph.lhomWithConstants A).reduct K
    have _ : (Language.graph.lhomWithConstants A).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [σ]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    have hsum' : (Sum.elim (fun x : ↥A ↦ (Language.graph.con x : K)) (default : Empty → K) ∘
        Sum.inl) = g := by ext x; exact hg x
    rw [hsum', Formula.realize_iExs]
    have hcongr : ∀ {S₁ S₂ : Language.graph.Structure K} (v'), S₁ = S₂ →
        (@Formula.Realize Language.graph K S₁ _ ξ v' ↔
          @Formula.Realize Language.graph K S₂ _ ξ v') := by
      rintro _ _ _ rfl; rfl
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u (), ?_⟩, fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, ?_⟩⟩
    · rw [hcongr _ hHK.symm] at hu
      simpa only [ξ, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
        Sum.elim_inl, Sum.elim_inr, and_assoc] using hu
    · rw [hcongr _ hHK.symm]
      simpa only [ξ, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
        Sum.elim_inl, Sum.elim_inr, and_assoc] using hy
  have huniq : ∀ (K : Type) (HK : SimpleGraph K) (hHK_acyc : HK.IsAcyclic) (g : ↥A → K)
      (c₀ : K) (hc₀₁ : HK.edist (g a₁) c₀ = r₁) (hc₀₂ : HK.edist c₀ (g a₂) = r₂)
      (hga : HK.edist (g a₁) (g a₂) = ((r₁ + r₂ : ℕ) : ℕ∞)),
      (∃ y : K, HK.edist (g a₁) y = r₁ ∧ HK.edist y (g a₂) = r₂ ∧ HK.edist y (g a) = k) ↔
        HK.edist c₀ (g a) = k := fun K HK hHK_acyc g c₀ hc₀₁ hc₀₂ hga ↦ by
    refine ⟨fun ⟨y, hy₁, hy₂, hyk⟩ ↦ ?_, fun hck ↦ ⟨c₀, hc₀₁, hc₀₂, hck⟩⟩
    have hd_lt : HK.edist (g a₁) (g a₂) < ⊤ := hga ▸ ENat.natCast_lt_top _
    have hsum_c : HK.edist (g a₁) c₀ + HK.edist c₀ (g a₂) = HK.edist (g a₁) (g a₂) := by
      rw [hc₀₁, hc₀₂, hga, ← Nat.cast_add]
    have hsum_y : HK.edist (g a₁) y + HK.edist y (g a₂) = HK.edist (g a₁) (g a₂) := by
      rw [hy₁, hy₂, hga, ← Nat.cast_add]
    have hc_mem := (mem_pathSet_iff_edist_add_eq hHK_acyc hd_lt).mpr hsum_c
    have hy_mem := (mem_pathSet_iff_edist_add_eq hHK_acyc hd_lt).mpr hsum_y
    have hr₁_le : r₁ ≤ HK.dist (g a₁) (g a₂) := Nat.cast_le.mp (by
      rw [← edist_eq_coe_dist' hd_lt, hga, Nat.cast_add]; exact le_self_add)
    have hyeq : y = c₀ :=
      (existsUnique_mem_pathSet_edist hHK_acyc (edist_eq_coe_dist' hd_lt) hr₁_le).1.unique
        ⟨hy_mem, hy₁⟩ ⟨hc_mem, hc₀₁⟩
    rwa [← hyeq]
  have hM_iff := (hreal_ctx M G_M hGM Subtype.val fun _ ↦ rfl).trans
    (huniq M G_M hGM_acyc Subtype.val c_M hcM₁ hcM₂ hsum)
  have hga_N : H.edist (Language.graph.con a₁ : N) (Language.graph.con a₂ : N) =
      ((r₁ + r₂ : ℕ) : ℕ∞) :=
    (realize_constGraphDistSent G_M hGM A (r₁ + r₂) a₁ a₂ N hmod H hHN).mpr hsum
  have hN_iff := (hreal_ctx N H hHN (fun x : ↥A ↦ (Language.graph.con x : N))
    fun _ ↦ rfl).trans (huniq N H hH_acyc (fun x : ↥A ↦ (Language.graph.con x : N))
      c_N hcN₁ hcN₂ hga_N)
  rw [← hM_iff, ← hN_iff]
  exact ⟨fun hN ↦ by_contra fun hnot ↦
    (Sentence.realize_not N).mp (hmod.realize_of_mem σ.not ((Sentence.realize_not M).mpr hnot)) hN,
    fun hM ↦ hmod.realize_of_mem σ hM⟩

/-- **Proposition 3.6 ($\omega$-stability of $\mathcal{T}_\infty$ in `Language.graph`)**:
`T_infty.IsOmegaStable`. -/
theorem isOmegaStable_T_infty : T_infty.IsOmegaStable := by
  rw [Theory.isOmegaStable_iff, Theory.isStableInPower_iff]
  intro M S_M _ hM A hA
  have hsg_M : M ⊨ Theory.simpleGraph :=
    hM.mono (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G_M, hGM_s⟩ := structure_eq_fromRel_of_model_simpleGraph hsg_M
  have hGM_acyc : G_M.IsAcyclic := ((model_T_infty_iff G_M).mp (hGM_s ▸ hM)).1
  let T := (Language.graph[[A]]).completeTheory M
  let pickM (p : T.CompleteType (Fin 1)) : T.ModelType :=
    Classical.choose (T.exists_modelType_is_realized_in p)
  let pickX (p : T.CompleteType (Fin 1)) : Fin 1 → pickM p :=
    Classical.choose (Classical.choose_spec (T.exists_modelType_is_realized_in p))
  have hpick_tp (p : T.CompleteType (Fin 1)) : T.typeOf (pickX p) = p :=
    Classical.choose_spec (Classical.choose_spec (T.exists_modelType_is_realized_in p))
  have hred_T (p : T.CompleteType (Fin 1)) :
      @Theory.Model Language.graph (pickM p)
        ((Language.graph.lhomWithConstants A).reduct (pickM p)) T_infty := by
    let g := Language.graph.lhomWithConstants A
    let _ : Language.graph.Structure (pickM p) := g.reduct (pickM p)
    have _ : g.IsExpansionOn (pickM p) := LHom.isExpansionOn_reduct g (pickM p)
    have _ : g.IsExpansionOn M := inferInstance
    rw [← LHom.onTheory_model (φ := g) (T := T_infty)]
    exact ⟨fun σ ⟨τ, hτ, hστ⟩ ↦ hστ ▸ (pickM p).is_model.realize_of_mem _
      ((g.realize_onSentence M τ).mpr (hM.realize_of_mem τ hτ))⟩
  have hsg_p (p : T.CompleteType (Fin 1)) :
      @Theory.Model Language.graph (pickM p)
        ((Language.graph.lhomWithConstants A).reduct (pickM p)) Theory.simpleGraph :=
    @Theory.Model.mono Language.graph (pickM p)
      ((Language.graph.lhomWithConstants A).reduct (pickM p)) _ _ (hred_T p)
      (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  let H (p : T.CompleteType (Fin 1)) : SimpleGraph (pickM p) :=
    Classical.choose (@structure_eq_fromRel_of_model_simpleGraph (pickM p)
      ((Language.graph.lhomWithConstants A).reduct (pickM p)) (hsg_p p))
  have hHs (p : T.CompleteType (Fin 1)) :
      (H p).structure = (Language.graph.lhomWithConstants A).reduct (pickM p) :=
    Classical.choose_spec (@structure_eq_fromRel_of_model_simpleGraph (pickM p)
      ((Language.graph.lhomWithConstants A).reduct (pickM p)) (hsg_p p))
  have hH_T (p : T.CompleteType (Fin 1)) :
      @Theory.Model Language.graph (pickM p) (H p).structure T_infty :=
    hHs p ▸ hred_T p
  have hH_acyc (p : T.CompleteType (Fin 1)) : (H p).IsAcyclic :=
    ((model_T_infty_iff (H p)).mp (hH_T p)).1
  have hed_A : ∀ p (a₁ a₂ : ↥A),
      (H p).edist (Language.graph.con a₁ : pickM p) (Language.graph.con a₂ : pickM p) =
        G_M.edist a₁.1 a₂.1 := fun p a₁ a₂ ↦
    enat_eq_of_forall_eq_natCast fun k ↦
      realize_constGraphDistSent G_M hGM_s A k a₁ a₂ (pickM p) (pickM p).is_model (H p) (hHs p)
  have hc_eq : ∀ p (a₁ a₂ a : ↥A) (r₁ r₂ : ℕ) (c_M : M) (c_p : pickM p),
      G_M.edist a₁.1 c_M = r₁ → G_M.edist c_M a₂.1 = r₂ →
      G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞) →
      (H p).edist (Language.graph.con a₁ : pickM p) c_p = r₁ →
      (H p).edist c_p (Language.graph.con a₂ : pickM p) = r₂ →
      (H p).edist c_p (Language.graph.con a : pickM p) = G_M.edist c_M a.1 :=
    fun p a₁ a₂ a r₁ r₂ c_M c_p hcM₁ hcM₂ hsum hcp₁ hcp₂ ↦
      enat_eq_of_forall_eq_natCast fun k ↦
        realize_constGraphMidDistSent G_M hGM_acyc hGM_s A a₁ a₂ a r₁ r₂ k c_M hcM₁ hcM₂ hsum
          (pickM p) (pickM p).is_model (H p) (hH_acyc p) (hHs p) c_p hcp₁ hcp₂
  have heq_tp : ∀ p q : T.CompleteType (Fin 1),
      (∀ a : ↥A, (H p).edist (pickX p 0) (Language.graph.con a : pickM p) =
        (H q).edist (pickX q 0) (Language.graph.con a : pickM q)) → p = q := by
    intro p q hed_b
    rw [← hpick_tp p, ← hpick_tp q]
    refine SetLike.ext fun σ ↦ ?_
    let φ : (Language.graph[[A]]).Formula (Fin 1) := Formula.equivSentence.symm σ
    have hσ_eq : σ = Formula.equivSentence φ := (Formula.equivSentence.apply_symm_apply σ).symm
    rw [hσ_eq, Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
    obtain ⟨n, u, φ₀, hφ₀⟩ := restrictFreeVar_constFormula φ
    obtain ⟨ψ, hψ, hiff⟩ := exists_isQF_distLang_of_graphBoundedFormula φ₀
    let _ : Language.graph.Structure (pickM p) := (Language.graph.lhomWithConstants A).reduct _
    have _ : (Language.graph.lhomWithConstants A).IsExpansionOn (pickM p) :=
      LHom.isExpansionOn_reduct _ _
    let _ : Language.graph.Structure (pickM q) := (Language.graph.lhomWithConstants A).reduct _
    have _ : (Language.graph.lhomWithConstants A).IsExpansionOn (pickM q) :=
      LHom.isExpansionOn_reduct _ _
    have hp_iff : φ.Realize (pickX p) ↔
        @BoundedFormula.Realize distLang (pickM p) (distStructure (H p)) (Fin n ⊕ Fin 1) 0 ψ
          (Sum.elim (fun i ↦ (Language.graph.con (u i) : pickM p)) (fun _ ↦ pickX p 0))
          default := by
      have hx_eq : pickX p = fun _ ↦ pickX p 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx_eq, hφ₀ (pickM p) (pickX p 0)]
      change @BoundedFormula.Realize Language.graph (pickM p)
        ((Language.graph.lhomWithConstants A).reduct (pickM p)) (Fin n ⊕ Fin 1) 0 φ₀ _ default ↔ _
      rw [← hHs p]
      exact hiff (pickM p) (H p) (hH_T p) _ default
    have hq_iff : φ.Realize (pickX q) ↔
        @BoundedFormula.Realize distLang (pickM q) (distStructure (H q)) (Fin n ⊕ Fin 1) 0 ψ
          (Sum.elim (fun i ↦ (Language.graph.con (u i) : pickM q)) (fun _ ↦ pickX q 0))
          default := by
      have hx_eq : pickX q = fun _ ↦ pickX q 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx_eq, hφ₀ (pickM q) (pickX q 0)]
      change @BoundedFormula.Realize Language.graph (pickM q)
        ((Language.graph.lhomWithConstants A).reduct (pickM q)) (Fin n ⊕ Fin 1) 0 φ₀ _ default ↔ _
      rw [← hHs q]
      exact hiff (pickM q) (H q) (hH_T q) _ default
    rw [hp_iff, hq_iff]
    refine realize_qf_distLang_congr_of_edist_eq (H p) (H q) ψ hψ ?_
    rintro ((i | _) | f₁) ((j | _) | f₂)
    · exact (hed_A p (u i) (u j)).trans (hed_A q (u i) (u j)).symm
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [@SimpleGraph.edist_comm _ (H p) (Language.graph.con (u i)) (pickX p 0),
        @SimpleGraph.edist_comm _ (H q) (Language.graph.con (u i)) (pickX q 0)]
      exact hed_b (u i)
    · exact Fin.elim0 f₂
    · exact hed_b (u j)
    · simp
    · exact Fin.elim0 f₂
    · exact Fin.elim0 f₁
    · exact Fin.elim0 f₁
    · exact Fin.elim0 f₁
  have hcard := card_completeType_le_of_edist_bridge G_M hGM_acyc A (T.CompleteType (Fin 1))
    (fun p ↦ pickM p) H hH_acyc (fun p a ↦ (Language.graph.con a : pickM p)) (fun p ↦ pickX p 0)
    hed_A hc_eq heq_tp
  have : Countable ↥A := Cardinal.mk_le_aleph0_iff.mp hA
  exact hcard.trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance)

private lemma realize_constDistAtomSent {M : Type} (G_M : SimpleGraph M)
    [distLang.Structure M] (hGM : distStructure G_M = ‹_›) (A : Set M)
    (k : ℕ) (a₁ a₂ : ↥A)
    (N : Type) [S_N : (distLang[[A]]).Structure N]
    (hmod : N ⊨ (distLang[[A]]).completeTheory M)
    (H : SimpleGraph N) (hHN : distStructure H = (distLang.lhomWithConstants A).reduct N) :
    H.edist (distLang.con a₁ : N) (distLang.con a₂ : N) = k ↔
      G_M.edist a₁.1 a₂.1 = k := by
  let σ : (distLang[[A]]).Sentence := BoundedFormula.constantsVarsEquiv.symm
    ((distAtomFormula k (.var a₁) (.var a₂)).relabel Sum.inl)
  have hreal_ctx : ∀ (K : Type) [SK : (distLang[[A]]).Structure K] (HK : SimpleGraph K)
      (hHK : distStructure HK = (distLang.lhomWithConstants A).reduct K)
      (g : ↥A → K) (hg : ∀ a : ↥A, (distLang.con a : K) = g a),
      K ⊨ σ ↔ HK.edist (g a₁) (g a₂) = k := fun K SK HK hHK g hg ↦ by
    let _ : distLang.Structure K := (distLang.lhomWithConstants A).reduct K
    have _ : (distLang.lhomWithConstants A).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [σ]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    have hsum : (Sum.elim (fun a : ↥A ↦ (distLang.con a : K)) (default : Empty → K) ∘
        Sum.inl) = g := by ext a; exact hg a
    have hcongr : ∀ {S₁ S₂ : distLang.Structure K}, S₁ = S₂ →
        (@Formula.Realize distLang K S₁ _ (distAtomFormula k (.var a₁) (.var a₂)) g ↔
          @Formula.Realize distLang K S₂ _ (distAtomFormula k (.var a₁) (.var a₂)) g) := by
      rintro _ _ rfl; rfl
    rw [hsum, hcongr hHK.symm]
    simp only [realize_distAtomFormula, Term.realize_var]
  have hM_iff := hreal_ctx M G_M hGM Subtype.val fun _ ↦ rfl
  have hN_iff := hreal_ctx N H hHN (fun a : ↥A ↦ (distLang.con a : N)) fun _ ↦ rfl
  rw [← hM_iff, ← hN_iff]
  exact ⟨fun hN ↦ by_contra fun hnot ↦
    (Sentence.realize_not N).mp (hmod.realize_of_mem σ.not ((Sentence.realize_not M).mpr hnot)) hN,
    fun hM ↦ hmod.realize_of_mem σ hM⟩

private lemma realize_constDistMidSent {M : Type} (G_M : SimpleGraph M) (hGM_acyc : G_M.IsAcyclic)
    [distLang.Structure M] (hGM : distStructure G_M = ‹_›) (A : Set M)
    (a₁ a₂ a : ↥A) (r₁ r₂ k : ℕ) (c_M : M)
    (hcM₁ : G_M.edist a₁.1 c_M = r₁) (hcM₂ : G_M.edist c_M a₂.1 = r₂)
    (hsum : G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞))
    (N : Type) [S_N : (distLang[[A]]).Structure N]
    (hmod : N ⊨ (distLang[[A]]).completeTheory M)
    (H : SimpleGraph N) (hH_acyc : H.IsAcyclic)
    (hHN : distStructure H = (distLang.lhomWithConstants A).reduct N)
    (c_N : N) (hcN₁ : H.edist (distLang.con a₁ : N) c_N = r₁)
    (hcN₂ : H.edist c_N (distLang.con a₂ : N) = r₂) :
    H.edist c_N (distLang.con a : N) = k ↔ G_M.edist c_M a.1 = k := by
  let ξ : distLang.Formula (↥A ⊕ Unit) :=
    distAtomFormula r₁ (.var (.inl a₁)) (.var (.inr ())) ⊓
      distAtomFormula r₂ (.var (.inr ())) (.var (.inl a₂)) ⊓
      distAtomFormula k (.var (.inr ())) (.var (.inl a))
  let σ : (distLang[[A]]).Sentence := BoundedFormula.constantsVarsEquiv.symm
    ((Formula.iExs Unit ξ).relabel Sum.inl)
  have hreal_ctx : ∀ (K : Type) [SK : (distLang[[A]]).Structure K] (HK : SimpleGraph K)
      (hHK : distStructure HK = (distLang.lhomWithConstants A).reduct K)
      (g : ↥A → K) (hg : ∀ x : ↥A, (distLang.con x : K) = g x),
      K ⊨ σ ↔ ∃ y : K, HK.edist (g a₁) y = r₁ ∧ HK.edist y (g a₂) = r₂ ∧
        HK.edist y (g a) = k := fun K SK HK hHK g hg ↦ by
    let _ : distLang.Structure K := (distLang.lhomWithConstants A).reduct K
    have _ : (distLang.lhomWithConstants A).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    rw [Sentence.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [σ]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    have hsum' : (Sum.elim (fun x : ↥A ↦ (distLang.con x : K)) (default : Empty → K) ∘
        Sum.inl) = g := by ext x; exact hg x
    rw [hsum', Formula.realize_iExs]
    have hcongr : ∀ {S₁ S₂ : distLang.Structure K} (v'), S₁ = S₂ →
        (@Formula.Realize distLang K S₁ _ ξ v' ↔
          @Formula.Realize distLang K S₂ _ ξ v') := by
      rintro _ _ _ rfl; rfl
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u (), ?_⟩, fun ⟨y, hy⟩ ↦ ⟨fun _ ↦ y, ?_⟩⟩
    · rw [hcongr _ hHK.symm] at hu
      simpa only [ξ, Formula.realize_inf, realize_distAtomFormula, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, and_assoc] using hu
    · rw [hcongr _ hHK.symm]
      simpa only [ξ, Formula.realize_inf, realize_distAtomFormula, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, and_assoc] using hy
  have huniq : ∀ (K : Type) (HK : SimpleGraph K) (hHK_acyc : HK.IsAcyclic) (g : ↥A → K)
      (c₀ : K) (hc₀₁ : HK.edist (g a₁) c₀ = r₁) (hc₀₂ : HK.edist c₀ (g a₂) = r₂)
      (hga : HK.edist (g a₁) (g a₂) = ((r₁ + r₂ : ℕ) : ℕ∞)),
      (∃ y : K, HK.edist (g a₁) y = r₁ ∧ HK.edist y (g a₂) = r₂ ∧ HK.edist y (g a) = k) ↔
        HK.edist c₀ (g a) = k := fun K HK hHK_acyc g c₀ hc₀₁ hc₀₂ hga ↦ by
    refine ⟨fun ⟨y, hy₁, hy₂, hyk⟩ ↦ ?_, fun hck ↦ ⟨c₀, hc₀₁, hc₀₂, hck⟩⟩
    have hd_lt : HK.edist (g a₁) (g a₂) < ⊤ := hga ▸ ENat.natCast_lt_top _
    have hsum_c : HK.edist (g a₁) c₀ + HK.edist c₀ (g a₂) = HK.edist (g a₁) (g a₂) := by
      rw [hc₀₁, hc₀₂, hga, ← Nat.cast_add]
    have hsum_y : HK.edist (g a₁) y + HK.edist y (g a₂) = HK.edist (g a₁) (g a₂) := by
      rw [hy₁, hy₂, hga, ← Nat.cast_add]
    have hc_mem := (mem_pathSet_iff_edist_add_eq hHK_acyc hd_lt).mpr hsum_c
    have hy_mem := (mem_pathSet_iff_edist_add_eq hHK_acyc hd_lt).mpr hsum_y
    have hr₁_le : r₁ ≤ HK.dist (g a₁) (g a₂) := Nat.cast_le.mp (by
      rw [← edist_eq_coe_dist' hd_lt, hga, Nat.cast_add]; exact le_self_add)
    have hyeq : y = c₀ :=
      (existsUnique_mem_pathSet_edist hHK_acyc (edist_eq_coe_dist' hd_lt) hr₁_le).1.unique
        ⟨hy_mem, hy₁⟩ ⟨hc_mem, hc₀₁⟩
    rwa [← hyeq]
  have hM_iff := (hreal_ctx M G_M hGM Subtype.val fun _ ↦ rfl).trans
    (huniq M G_M hGM_acyc Subtype.val c_M hcM₁ hcM₂ hsum)
  have hga_N : H.edist (distLang.con a₁ : N) (distLang.con a₂ : N) = ((r₁ + r₂ : ℕ) : ℕ∞) :=
    (realize_constDistAtomSent G_M hGM A (r₁ + r₂) a₁ a₂ N hmod H hHN).mpr hsum
  have hN_iff := (hreal_ctx N H hHN (fun x : ↥A ↦ (distLang.con x : N))
    fun _ ↦ rfl).trans (huniq N H hH_acyc (fun x : ↥A ↦ (distLang.con x : N))
      c_N hcN₁ hcN₂ hga_N)
  rw [← hM_iff, ← hN_iff]
  exact ⟨fun hN ↦ by_contra fun hnot ↦
    (Sentence.realize_not N).mp (hmod.realize_of_mem σ.not ((Sentence.realize_not M).mpr hnot)) hN,
    fun hM ↦ hmod.realize_of_mem σ hM⟩

/-- **Proposition 3.6 ($\omega$-stability of $\mathcal{T}_\infty$ in `distLang`)**:
`T_infty_dist.IsOmegaStable`. -/
theorem isOmegaStable_T_infty_dist : T_infty_dist.IsOmegaStable := by
  rw [Theory.isOmegaStable_iff, Theory.isStableInPower_iff]
  intro M S_M _ hM A hA
  obtain ⟨_, hGM_acyc, hGM_s⟩ := ofDistGraph_models_T_infty M
  let G_M := ofDistGraph M
  let T := (distLang[[A]]).completeTheory M
  let pickM (p : T.CompleteType (Fin 1)) : T.ModelType :=
    Classical.choose (T.exists_modelType_is_realized_in p)
  let pickX (p : T.CompleteType (Fin 1)) : Fin 1 → pickM p :=
    Classical.choose (Classical.choose_spec (T.exists_modelType_is_realized_in p))
  have hpick_tp (p : T.CompleteType (Fin 1)) : T.typeOf (pickX p) = p :=
    Classical.choose_spec (Classical.choose_spec (T.exists_modelType_is_realized_in p))
  have hred_T (p : T.CompleteType (Fin 1)) :
      @Theory.Model distLang (pickM p)
        ((distLang.lhomWithConstants A).reduct (pickM p)) T_infty_dist := by
    let g := distLang.lhomWithConstants A
    let _ : distLang.Structure (pickM p) := g.reduct (pickM p)
    have _ : g.IsExpansionOn (pickM p) := LHom.isExpansionOn_reduct g (pickM p)
    have _ : g.IsExpansionOn M := inferInstance
    rw [← LHom.onTheory_model (φ := g) (T := T_infty_dist)]
    exact ⟨fun σ ⟨τ, hτ, hστ⟩ ↦ hστ ▸ (pickM p).is_model.realize_of_mem _
      ((g.realize_onSentence M τ).mpr (hM.realize_of_mem τ hτ))⟩
  let H (p : T.CompleteType (Fin 1)) : SimpleGraph (pickM p) :=
    @ofDistGraph (pickM p) ((distLang.lhomWithConstants A).reduct (pickM p))
  have hH_all (p : T.CompleteType (Fin 1)) :=
    @ofDistGraph_models_T_infty (pickM p) ((distLang.lhomWithConstants A).reduct (pickM p))
      (hred_T p)
  have hed_A : ∀ p (a₁ a₂ : ↥A),
      (H p).edist (distLang.con a₁ : pickM p) (distLang.con a₂ : pickM p) =
        G_M.edist a₁.1 a₂.1 := fun p a₁ a₂ ↦
    enat_eq_of_forall_eq_natCast fun k ↦
      realize_constDistAtomSent G_M hGM_s A k a₁ a₂ (pickM p) (pickM p).is_model (H p)
        (hH_all p).2.2
  have hc_eq : ∀ p (a₁ a₂ a : ↥A) (r₁ r₂ : ℕ) (c_M : M) (c_p : pickM p),
      G_M.edist a₁.1 c_M = r₁ → G_M.edist c_M a₂.1 = r₂ →
      G_M.edist a₁.1 a₂.1 = ((r₁ + r₂ : ℕ) : ℕ∞) →
      (H p).edist (distLang.con a₁ : pickM p) c_p = r₁ →
      (H p).edist c_p (distLang.con a₂ : pickM p) = r₂ →
      (H p).edist c_p (distLang.con a : pickM p) = G_M.edist c_M a.1 :=
    fun p a₁ a₂ a r₁ r₂ c_M c_p hcM₁ hcM₂ hsum hcp₁ hcp₂ ↦
      enat_eq_of_forall_eq_natCast fun k ↦
        realize_constDistMidSent G_M hGM_acyc hGM_s A a₁ a₂ a r₁ r₂ k c_M hcM₁ hcM₂ hsum
          (pickM p) (pickM p).is_model (H p) (hH_all p).2.1 (hH_all p).2.2 c_p hcp₁ hcp₂
  have heq_tp : ∀ p q : T.CompleteType (Fin 1),
      (∀ a : ↥A, (H p).edist (pickX p 0) (distLang.con a : pickM p) =
        (H q).edist (pickX q 0) (distLang.con a : pickM q)) → p = q := by
    intro p q hed_b
    rw [← hpick_tp p, ← hpick_tp q]
    refine SetLike.ext fun σ ↦ ?_
    let φ : (distLang[[A]]).Formula (Fin 1) := Formula.equivSentence.symm σ
    have hσ_eq : σ = Formula.equivSentence φ := (Formula.equivSentence.apply_symm_apply σ).symm
    rw [hσ_eq, Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
    obtain ⟨n, u, φ₀, hφ₀⟩ := restrictFreeVar_constFormula φ
    obtain ⟨ψ, hψ, hiff⟩ := qe_T_infty_dist.exists_isQF φ₀
    let _ : distLang.Structure (pickM p) := (distLang.lhomWithConstants A).reduct _
    have _ : (distLang.lhomWithConstants A).IsExpansionOn (pickM p) :=
      LHom.isExpansionOn_reduct _ _
    let _ : distLang.Structure (pickM q) := (distLang.lhomWithConstants A).reduct _
    have _ : (distLang.lhomWithConstants A).IsExpansionOn (pickM q) :=
      LHom.isExpansionOn_reduct _ _
    have hp_iff : φ.Realize (pickX p) ↔
        @BoundedFormula.Realize distLang (pickM p) (distStructure (H p)) (Fin n ⊕ Fin 1) 0 ψ
          (Sum.elim (fun i ↦ (distLang.con (u i) : pickM p)) (fun _ ↦ pickX p 0))
          default := by
      have hx_eq : pickX p = fun _ ↦ pickX p 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx_eq, hφ₀ (pickM p) (pickX p 0)]
      have hreal_mod := BoundedFormula.realize_iff.mp
        (@Theory.ModelsBoundedFormula.realize_boundedFormula distLang T_infty_dist _ 0 _ hiff
          (pickM p) ((distLang.lhomWithConstants A).reduct (pickM p)) (hred_T p) ⟨pickX p 0⟩
          (Sum.elim (fun i ↦ (distLang.con (u i) : pickM p)) (fun _ ↦ pickX p 0)) default)
      rw [Formula.Realize, hreal_mod, (hH_all p).2.2]
    have hq_iff : φ.Realize (pickX q) ↔
        @BoundedFormula.Realize distLang (pickM q) (distStructure (H q)) (Fin n ⊕ Fin 1) 0 ψ
          (Sum.elim (fun i ↦ (distLang.con (u i) : pickM q)) (fun _ ↦ pickX q 0))
          default := by
      have hx_eq : pickX q = fun _ ↦ pickX q 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hx_eq, hφ₀ (pickM q) (pickX q 0)]
      have hreal_mod := BoundedFormula.realize_iff.mp
        (@Theory.ModelsBoundedFormula.realize_boundedFormula distLang T_infty_dist _ 0 _ hiff
          (pickM q) ((distLang.lhomWithConstants A).reduct (pickM q)) (hred_T q) ⟨pickX q 0⟩
          (Sum.elim (fun i ↦ (distLang.con (u i) : pickM q)) (fun _ ↦ pickX q 0)) default)
      rw [Formula.Realize, hreal_mod, (hH_all q).2.2]
    rw [hp_iff, hq_iff]
    refine realize_qf_distLang_congr_of_edist_eq (H p) (H q) ψ hψ ?_
    rintro ((i | _) | f₁) ((j | _) | f₂)
    · exact (hed_A p (u i) (u j)).trans (hed_A q (u i) (u j)).symm
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [@SimpleGraph.edist_comm _ (H p) (distLang.con (u i)) (pickX p 0),
        @SimpleGraph.edist_comm _ (H q) (distLang.con (u i)) (pickX q 0)]
      exact hed_b (u i)
    · exact Fin.elim0 f₂
    · exact hed_b (u j)
    · simp
    · exact Fin.elim0 f₂
    · exact Fin.elim0 f₁
    · exact Fin.elim0 f₁
    · exact Fin.elim0 f₁
  have hcard := card_completeType_le_of_edist_bridge G_M hGM_acyc A (T.CompleteType (Fin 1))
    (fun p ↦ pickM p) H (fun p ↦ (hH_all p).2.1)
    (fun p a ↦ (distLang.con a : pickM p)) (fun p ↦ pickX p 0) hed_A hc_eq heq_tp
  have : Countable ↥A := Cardinal.mk_le_aleph0_iff.mp hA
  exact hcard.trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance)

end Papers.arxiv_2309_00991
