module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Trygub, "Full Characterization of
   Color Degree Sequences in Complete Graphs Without Tricolored Triangles", arXiv:2304.14579,
   https://arxiv.org/abs/2304.14579. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2304_14579.Setup

/-!
# Main Color-Degree Inequality and Logarithmic Minimum Bound (`arXiv:2304.14579`)

Formalizes Section 3 (Theorem 1.5) and the deduction of the Fujita–Li–Zhang logarithmic upper
bound on the minimum color degree (Theorem 1.2) from Anton Trygub's paper *Full Characterization of
Color Degree Sequences in Complete Graphs Without Tricolored Triangles* (`arXiv:2304.14579`).

## Main declarations

- `Papers.arxiv_2304_14579.sum_inv_two_pow_colorDegree_ge_one` (Theorem 1.5)
- `Papers.arxiv_2304_14579.exists_two_pow_colorDegree_le_card` (exact power form of Theorem 1.2)
- `Papers.arxiv_2304_14579.exists_colorDegree_le_log2` (Theorem 1.2)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.14579v1`):
- Theorem 1.5 (L239–L243, proof L297–L339): `sum_inv_two_pow_colorDegree_ge_one`
- Theorem 1.2 (L206–L211, proof L244–L248): `exists_colorDegree_le_log2`

## Formalization notes

In the inductive step of Section 3 (L312), we explicitly choose a connected component of the
disconnected color containing at least one edge of that color so that the compressed graph has
strictly fewer vertices.
-/

public section

namespace Papers.arxiv_2304_14579

open SimpleGraph

section MainInequality

private lemma colorDegree_le_card_sub_one {V K : Type*} [Fintype V]
    (C : TopEdgeLabeling V K) (v : V) : C.colorDegree v ≤ Fintype.card V - 1 := by
  classical
  have hdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext u
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  exact (C.colorDegree_le_degree v).trans hdeg.le

private lemma inv_two_pow_anti {a b : ℕ} (h : a ≤ b) :
    (1 : ℝ) / (2 : ℝ) ^ b ≤ (1 : ℝ) / (2 : ℝ) ^ a := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

private lemma base_case_card_three {V K : Type*} [Fintype V] (hcard : Fintype.card V = 3)
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    (1 : ℝ) ≤ ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := by
  classical
  let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let v₀ := e.symm 0
  let v₁ := e.symm 1
  let v₂ := e.symm 2
  have h01 : v₀ ≠ v₁ := e.symm.injective.ne (by decide)
  have h12 : v₁ ≠ v₂ := e.symm.injective.ne (by decide)
  have h20 : v₂ ≠ v₀ := e.symm.injective.ne (by decide)
  have huniv : ∀ w : V, w = v₀ ∨ w = v₁ ∨ w = v₂ := by
    intro w
    have hw : e w = 0 ∨ e w = 1 ∨ e w = 2 := by
      generalize hk : e w = k
      fin_cases k <;> simp
    rcases hw with h | h | h
    · exact Or.inl (by simpa [v₀] using congrArg e.symm h)
    · exact Or.inr (Or.inl (by simpa [v₁] using congrArg e.symm h))
    · exact Or.inr (Or.inr (by simpa [v₂] using congrArg e.symm h))
  have hex_le1 : ∃ u : V, C.colorDegree u ≤ 1 := by
    rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC h01 h12 h20 with heq | heq | heq
    · refine ⟨v₁, ?_⟩
      have hsub : C.incidentColorSet v₁ ⊆ {C.get v₀ v₁ h01} := by
        rintro c hc
        rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨w, hw, rfl⟩
        simp only [Set.mem_singleton_iff]
        rcases huniv w with rfl | rfl | rfl
        · exact EdgeLabeling.get_comm v₀ v₁ hw
        · exact absurd rfl hw
        · exact heq.symm
      rw [EdgeLabeling.colorDegree_def]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · refine ⟨v₂, ?_⟩
      have hsub : C.incidentColorSet v₂ ⊆ {C.get v₁ v₂ h12} := by
        rintro c hc
        rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨w, hw, rfl⟩
        simp only [Set.mem_singleton_iff]
        rcases huniv w with rfl | rfl | rfl
        · exact heq.symm
        · exact EdgeLabeling.get_comm v₁ v₂ hw
        · exact absurd rfl hw
      rw [EdgeLabeling.colorDegree_def]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · refine ⟨v₀, ?_⟩
      have hsub : C.incidentColorSet v₀ ⊆ {C.get v₀ v₁ h01} := by
        rintro c hc
        rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨w, hw, rfl⟩
        simp only [Set.mem_singleton_iff]
        rcases huniv w with rfl | rfl | rfl
        · exact absurd rfl hw
        · rfl
        · rw [EdgeLabeling.get_comm v₂ v₀ hw]
          exact heq
      rw [EdgeLabeling.colorDegree_def]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  obtain ⟨u, hu⟩ := hex_le1
  have hle2 : ∀ v : V, C.colorDegree v ≤ 2 := fun v ↦ by
    have := colorDegree_le_card_sub_one C v
    omega
  have hsplit : ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v =
      (1 : ℝ) / (2 : ℝ) ^ C.colorDegree u +
      ∑ v ∈ Finset.univ.erase u, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  rw [hsplit]
  have hu_ge : (1 : ℝ) / 2 ≤ (1 : ℝ) / (2 : ℝ) ^ C.colorDegree u := by
    simpa using inv_two_pow_anti hu
  have hrest_ge : (1 : ℝ) / 2 ≤
      ∑ v ∈ Finset.univ.erase u, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := by
    have hterm : ∀ v ∈ Finset.univ.erase u,
        (1 : ℝ) / 4 ≤ (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := fun v _ ↦ by
      have := inv_two_pow_anti (hle2 v)
      norm_num at this ⊢
      exact this
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      at hsum
    simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  linarith

private lemma sum_inv_two_pow_aux :
    ∀ n : ℕ, 1 ≤ n →
      ∀ {V K : Type*} [Fintype V], Fintype.card V = n →
        ∀ {C : TopEdgeLabeling V K}, C.IsGallaiColoring →
          (1 : ℝ) ≤ ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V K _ hcard C hC
    classical
    by_cases hle3 : n ≤ 3
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have hd0 : C.colorDegree u = 0 := by
          have := colorDegree_le_card_sub_one C u
          omega
        have huniq : Finset.univ = ({u} : Finset V) := by
          ext v
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim v u
        rw [huniq, Finset.sum_singleton, hd0]
        norm_num
      · have hle1 : ∀ v : V, C.colorDegree v ≤ 1 := fun v ↦ by
          have := colorDegree_le_card_sub_one C v
          omega
        have hsum : ∑ _v : V, ((1 : ℝ) / 2) ≤
            ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v :=
          Finset.sum_le_sum fun v _ ↦ by simpa using inv_two_pow_anti (hle1 v)
        rw [Finset.sum_const, Finset.card_univ, hcard] at hsum
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum
        linarith
      · exact base_case_card_three hcard hC
    · have hge4 : 4 ≤ n := by omega
      by_cases h2 : C.colorSet.ncard ≤ 2
      · have hle2 : ∀ v : V, C.colorDegree v ≤ 2 := fun v ↦ by
          have hsub : C.incidentColorSet v ⊆ C.colorSet := by
            rintro c hc
            rcases EdgeLabeling.mem_incidentColorSet_iff.mp hc with ⟨u, hu, rfl⟩
            exact TopEdgeLabeling.mem_colorSet_of_ne hu
          rw [EdgeLabeling.colorDegree_def]
          exact (Set.ncard_le_ncard hsub C.finite_colorSet).trans h2
        have hsum : ∑ _v : V, ((1 : ℝ) / 4) ≤
            ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v :=
          Finset.sum_le_sum fun v _ ↦ by
            have := inv_two_pow_anti (hle2 v)
            norm_num at this ⊢
            exact this
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge4
        linarith
      · have h3 : 3 ≤ C.colorSet.ncard := by omega
        obtain ⟨c, hc_mem, hdisc⟩ := exists_disconnected_color_of_three_colors hC h3
        obtain ⟨u₀, v₀, huv₀, hcol₀⟩ := TopEdgeLabeling.mem_colorSet_iff.mp hc_mem
        let A : (C.labelGraph c).ConnectedComponent := (C.labelGraph c).connectedComponentMk u₀
        have hu₀A : u₀ ∈ A.supp := rfl
        have hv₀A : v₀ ∈ A.supp := by
          have hadj : (C.labelGraph c).Adj u₀ v₀ :=
            (TopEdgeLabeling.labelGraph_adj u₀ v₀).mpr ⟨huv₀, hcol₀⟩
          change (C.labelGraph c).connectedComponentMk v₀ = A
          exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
        have hex_out : ∃ w₀ : V, w₀ ∉ A.supp := by
          by_contra hall
          push Not at hall
          apply hdisc
          have : Nonempty V := ⟨u₀⟩
          refine ⟨fun x y ↦ ?_⟩
          have hx : (C.labelGraph c).connectedComponentMk x = A := hall x
          have hy : (C.labelGraph c).connectedComponentMk y = A := hall y
          exact SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm)
        obtain ⟨w₀, hw₀⟩ := hex_out
        -- Compressed graph W on (V \ A) ∪ {u₀}
        let W := {v : V // v ∉ A.supp ∨ v = u₀}
        let C_W : TopEdgeLabeling W K := C.pullback (Function.Embedding.subtype _)
        have hC_W : C_W.IsGallaiColoring := hC.pullback _
        have hcardW_pos : 1 ≤ Fintype.card W :=
          Fintype.card_pos_iff.mpr ⟨⟨u₀, Or.inr rfl⟩⟩
        have hcardW_lt : Fintype.card W < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := v₀) fun hv₀W ↦
            hv₀W.elim (fun hnot ↦ hnot hv₀A) (fun heq ↦ huv₀ heq.symm)
        have hIH_W : (1 : ℝ) ≤ ∑ x : W, (1 : ℝ) / (2 : ℝ) ^ C_W.colorDegree x :=
          ih (Fintype.card W) hcardW_lt hcardW_pos rfl hC_W
        -- Induced graph on A.supp
        let C_A : TopEdgeLabeling A.supp K := C.pullback (Function.Embedding.subtype _)
        have hC_A : C_A.IsGallaiColoring := hC.pullback _
        have hcardA_pos : 1 ≤ Fintype.card A.supp :=
          Fintype.card_pos_iff.mpr ⟨⟨u₀, hu₀A⟩⟩
        have hcardA_lt : Fintype.card A.supp < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt hw₀
        have hIH_A : (1 : ℝ) ≤ ∑ x : A.supp, (1 : ℝ) / (2 : ℝ) ^ C_A.colorDegree x :=
          ih (Fintype.card A.supp) hcardA_lt hcardA_pos rfl hC_A
        -- Degrees outside A are unchanged in W
        let aW : W := ⟨u₀, Or.inr rfl⟩
        let k : ℕ := C_W.colorDegree aW
        have hdeg_out : ∀ v : V, (hv : v ∉ A.supp) →
            C_W.colorDegree ⟨v, Or.inl hv⟩ = C.colorDegree v := by
          intro v hv
          have hset : C_W.incidentColorSet ⟨v, Or.inl hv⟩ = C.incidentColorSet v := by
            ext col
            simp only [EdgeLabeling.mem_incidentColorSet_iff, top_adj]
            constructor
            · rintro ⟨y, hvy, rfl⟩
              exact ⟨y.1, Subtype.coe_ne_coe.mpr hvy, rfl⟩
            · rintro ⟨y, hvy, rfl⟩
              by_cases hyA : y ∈ A.supp
              · have hvu₀ : v ≠ u₀ := fun h ↦ hv (h ▸ hu₀A)
                refine ⟨aW, fun h ↦ hvu₀ (congrArg Subtype.val h), ?_⟩
                calc C.get v u₀ hvu₀
                    = C.get u₀ v hvu₀.symm := EdgeLabeling.get_comm u₀ v hvu₀
                  _ = C.get y v hvy.symm :=
                      color_eq_of_mem_connectedComponent hC hu₀A hyA hv hvu₀.symm hvy.symm
                  _ = C.get v y hvy := EdgeLabeling.get_comm v y hvy.symm
              · exact ⟨⟨y, Or.inl hyA⟩, fun h ↦ hvy (congrArg Subtype.val h), rfl⟩
          rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def, hset]
        -- Degrees inside A satisfy d(v) ≤ d_1(v) + k
        have hdeg_in : ∀ x : A.supp, C.colorDegree x.1 ≤ C_A.colorDegree x + k := by
          intro x
          have hsub : C.incidentColorSet x.1 ⊆
              C_A.incidentColorSet x ∪ C_W.incidentColorSet aW := by
            rintro col hcol
            rcases EdgeLabeling.mem_incidentColorSet_iff.mp hcol with ⟨y, hxy, rfl⟩
            by_cases hyA : y ∈ A.supp
            · left
              exact EdgeLabeling.mem_incidentColorSet_iff.mpr
                ⟨⟨y, hyA⟩, fun h ↦ hxy (congrArg Subtype.val h), rfl⟩
            · right
              refine EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨⟨y, Or.inl hyA⟩, ?_, ?_⟩
              · intro h
                have huy : u₀ = y := congrArg Subtype.val h
                exact hyA (huy ▸ hu₀A)
              · change C.get u₀ y _ = C.get x.1 y hxy
                exact color_eq_of_mem_connectedComponent hC hu₀A x.2 hyA _ _
          rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def,
            show k = (C_W.incidentColorSet aW).ncard from rfl]
          calc (C.incidentColorSet x.1).ncard
              ≤ (C_A.incidentColorSet x ∪ C_W.incidentColorSet aW).ncard :=
                Set.ncard_le_ncard hsub
                  ((C_A.finite_incidentColorSet_of_finite x).union
                    (C_W.finite_incidentColorSet_of_finite aW))
            _ ≤ (C_A.incidentColorSet x).ncard + (C_W.incidentColorSet aW).ncard :=
                Set.ncard_union_le _ _
        -- Relate the sum over W to the sum over V \ A plus 1 / 2^k
        have hsum_W_eq : ∑ x : W, (1 : ℝ) / (2 : ℝ) ^ C_W.colorDegree x =
            (∑ v ∈ Finset.univ.filter (· ∉ A.supp), (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v) +
              (1 : ℝ) / (2 : ℝ) ^ k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aW), add_comm]
          congr 1
          refine Finset.sum_nbij (fun x : W ↦ x.1) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases x.2 with hnot | heq
            · exact hnot
            · exact absurd (Subtype.ext heq) (Finset.mem_erase.mp hx).1
          · intro x _ y _ hxy
            exact Subtype.ext hxy
          · intro v hv
            have hv_not : v ∉ A.supp := (Finset.mem_filter.mp hv).2
            refine ⟨⟨v, Or.inl hv_not⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
            intro heq
            have hvu : v = u₀ := congrArg Subtype.val heq
            exact hv_not (hvu ▸ hu₀A)
          · intro x hx
            have hx_not : x.1 ∉ A.supp := by
              rcases x.2 with hnot | heq
              · exact hnot
              · exact absurd (Subtype.ext heq) (Finset.mem_erase.mp hx).1
            rw [hdeg_out x.1 hx_not]
        -- Relate the sum over A.supp to the sum over V ∩ A
        have hsum_A_le : (1 : ℝ) / (2 : ℝ) ^ k *
              (∑ x : A.supp, (1 : ℝ) / (2 : ℝ) ^ C_A.colorDegree x) ≤
            ∑ v ∈ Finset.univ.filter (· ∈ A.supp), (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := by
          rw [Finset.mul_sum]
          have hbij : ∑ x : A.supp, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree x.1 =
              ∑ v ∈ Finset.univ.filter (· ∈ A.supp), (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v := by
            refine Finset.sum_nbij (fun x : A.supp ↦ x.1) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
            · intro x _ y _ hxy; exact Subtype.ext hxy
            · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [← hbij]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hpow : (1 : ℝ) / (2 : ℝ) ^ k * ((1 : ℝ) / (2 : ℝ) ^ C_A.colorDegree x) =
              (1 : ℝ) / (2 : ℝ) ^ (C_A.colorDegree x + k) := by
            rw [pow_add, mul_comm ((2 : ℝ) ^ C_A.colorDegree x)]
            ring
          rw [hpow]
          exact inv_two_pow_anti (hdeg_in x)
        -- Combine both halves
        have hpart : ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v =
            (∑ v ∈ Finset.univ.filter (· ∈ A.supp), (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v) +
            (∑ v ∈ Finset.univ.filter (· ∉ A.supp), (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A.supp) _).symm
        have hmul_pos : (1 : ℝ) / (2 : ℝ) ^ k ≤
            (1 : ℝ) / (2 : ℝ) ^ k * (∑ x : A.supp, (1 : ℝ) / (2 : ℝ) ^ C_A.colorDegree x) := by
          have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ k := by positivity
          nlinarith
        linarith

/-- **Main Color-Degree Inequality** (Theorem 1.5): in any Gallai coloring of the complete graph
on a nonempty finite vertex set `V`,
`∑ v : V, 1 / 2 ^ (C.colorDegree v) ≥ 1`. -/
theorem sum_inv_two_pow_colorDegree_ge_one {V K : Type*} [Fintype V] [Nonempty V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    (1 : ℝ) ≤ ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v :=
  sum_inv_two_pow_aux (Fintype.card V) (Fintype.card_pos) rfl hC

/-- **Fujita–Li–Zhang Bound** (exact integer power form of Theorem 1.2): in any Gallai coloring of
the complete graph on a nonempty finite vertex set `V`, there exists a vertex `v` with
`2 ^ (C.colorDegree v) ≤ Fintype.card V`. -/
theorem exists_two_pow_colorDegree_le_card {V K : Type*} [Fintype V] [Nonempty V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    ∃ v : V, 2 ^ C.colorDegree v ≤ Fintype.card V := by
  obtain ⟨v₀, _, hv₀⟩ :=
    Finset.exists_min_image Finset.univ C.colorDegree Finset.univ_nonempty
  refine ⟨v₀, ?_⟩
  have h1 : (1 : ℝ) ≤ ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v :=
    sum_inv_two_pow_colorDegree_ge_one hC
  have h2 : ∑ v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v ≤
      ∑ _v : V, (1 : ℝ) / (2 : ℝ) ^ C.colorDegree v₀ :=
    Finset.sum_le_sum fun v _ ↦ inv_two_pow_anti (hv₀ v (Finset.mem_univ v))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : (1 : ℝ) ≤ (Fintype.card V : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ C.colorDegree v₀) :=
    h1.trans h2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ C.colorDegree v₀ := by positivity
  have h4 : (2 : ℝ) ^ C.colorDegree v₀ ≤ (Fintype.card V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h3 hpos.le
    rw [one_mul, mul_assoc, one_div_mul_cancel hpos.ne', mul_one] at hmul
    exact hmul
  exact_mod_cast h4

/-- **Fujita–Li–Zhang Theorem** (Theorem 1.2, Fujita–Li–Zhang 2018, Theorem 3): in any Gallai
coloring of the complete graph on a nonempty finite vertex set `V`, there exists a vertex `v`
whose color degree satisfies `d(v) ≤ log₂ |V|`. -/
theorem exists_colorDegree_le_log2 {V K : Type*} [Fintype V] [Nonempty V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    ∃ v : V, (C.colorDegree v : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
  obtain ⟨v, hv⟩ := exists_two_pow_colorDegree_le_card hC
  refine ⟨v, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hcard_pos, Real.rpow_natCast]
  exact_mod_cast hv

end MainInequality

end Papers.arxiv_2304_14579
