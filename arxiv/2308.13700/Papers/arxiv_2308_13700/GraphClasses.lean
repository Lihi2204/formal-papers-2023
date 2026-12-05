module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2308_13700.Defs
public import Papers.arxiv_2308_13700.MinRank
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Table 1 Graph Families: Complete, Path, Cycle, and Tree Graphs

Formalizes the complete-graph, path, cycle, and tree rows of Table 1 in Section 4.2 of
`arXiv:2308.13700` (`main.tex:185-205`):

- **Complete graph ($n$-GHZ state, `main.tex:204`)**: `scNumber_top` ($\mathbb{c}_2(K_n) = 1$).
- **Path graph (`main.tex:195`)**: `scNumber_pathGraph` ($\mathbb{c}_2(P_n) = n - 1$).
- **Cycle graph (`main.tex:197`)**: `scNumber_cycleGraph` ($\mathbb{c}_2(C_n) = n - 2$ for
  $n \ge 3$).
- **Trees (`main.tex:199`)**: counterexample `exists_isTree_scNumber_gt_card_sub_two` showing
  that path trees satisfy $\mathbb{c}_2(P_3) = 2 > 3 - 2$, and the sharp repair
  `scNumber_le_card_sub_two_of_isTree_of_exists_degree_ge_three` proving
  $\mathbb{c}_2(T) \le n - 2$ for every non-path finite tree.
-/

public section

namespace Papers.arxiv_2308_13700

open scoped Matrix

/-- **Table 1 — Complete Graph ($n$-GHZ state, `main.tex:204`)**: For `2 ≤ Fintype.card V`,
$\mathbb{c}_2(K_n) = 1$. -/
theorem scNumber_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    scNumber (⊤ : SimpleGraph V) = 1 := by
  have hsys : IsSCSystem (⊤ : SimpleGraph V) {Finset.univ} := by
    rw [isSCSystem_iff]
    simp
  have hle : scNumber (⊤ : SimpleGraph V) ≤ 1 := by
    simpa using scNumber_le_card hsys
  have hne : (⊤ : SimpleGraph V) ≠ ⊥ := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    intro h
    have hadj : (⊤ : SimpleGraph V).Adj a b := hab
    rw [h] at hadj
    exact hadj
  have hpos : scNumber (⊤ : SimpleGraph V) ≠ 0 :=
    mt scNumber_eq_zero_iff.mp hne
  omega

/-- **Table 1 — Path Graph (`main.tex:195`)**: For all `n ≥ 1`, $\mathbb{c}_2(P_n) = n - 1$. -/
theorem scNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    scNumber (SimpleGraph.pathGraph n) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlo : n - 1 ≤ scNumber (SimpleGraph.pathGraph n) := by
    have hmr := SimpleGraph.minRank_pathGraph n (ZMod 2)
    have := minRank_le_scNumber (SimpleGraph.pathGraph n)
    omega
  have hhi : scNumber (SimpleGraph.pathGraph n) ≤ n - 1 := by
    simpa using scNumber_le_card_sub_one (SimpleGraph.pathGraph n)
  omega

/-- Helper: explicit `Fin.val` characterization of `(cycleGraph (m + 1)).Adj`. -/
private lemma cycleGraph_adj_val {m : ℕ} (hm : 3 ≤ m) (x y : Fin (m + 1)) :
    (SimpleGraph.cycleGraph (m + 1)).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
        (x.val = 0 ∧ y.val = m) ∨ (x.val = m ∧ y.val = 0)) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin (m + 1),
      (a - b).val = if b.val ≤ a.val then a.val - b.val else m + 1 + a.val - b.val := by
    intro a b
    rw [Fin.val_sub]
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : b.val ≤ a.val
    · simp only [hle, ↓reduceIte]
      have h1 : m + 1 - b.val + a.val = (m + 1) + (a.val - b.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      have h1 : m + 1 - b.val + a.val = m + 1 + a.val - b.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [hsub x y, hsub y x]
  have hx := x.isLt; have hy := y.isLt
  split_ifs <;> omega

/-- **Table 1 — Cycle Graph (`main.tex:197`)**: Upper bound $\mathbb{c}_2(C_n) \le n - 2$ for
all `n ≥ 3`. -/
private lemma scNumber_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    scNumber (SimpleGraph.cycleGraph n) ≤ n - 2 := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 2
    · subst hm3
      rw [SimpleGraph.cycleGraph_three_eq_top, scNumber_top (by simp)]
    · have hm : 3 ≤ m := by omega
      have hIH := ih hm
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let v0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let vm1 : Fin (m + 1) := ⟨m - 1, by omega⟩
      let A : Finset (Fin (m + 1)) := {last, v0, vm1}
      let G₁ := subgraphCompl (SimpleGraph.cycleGraph (m + 1)) (A : Set (Fin (m + 1)))
      have hadj_c := cycleGraph_adj_val hm
      have hiso : ∀ u : Fin (m + 1), ¬ G₁.Adj last u := by
        intro u hu
        rw [subgraphCompl_adj] at hu
        have hlastA : last ∈ (A : Set (Fin (m + 1))) := by simp [A]
        have hu_iff : u ∈ (A : Set (Fin (m + 1))) ↔ u = last ∨ u = v0 ∨ u = vm1 := by
          simp [A]
        have hadj_last : (SimpleGraph.cycleGraph (m + 1)).Adj last u ↔ u = v0 ∨ u = vm1 := by
          rw [hadj_c]
          have huLt := u.isLt
          constructor
          · intro h
            rcases h with h | h | ⟨h1, _⟩ | ⟨_, h2⟩
            · simp only [last] at h; omega
            · right; exact Fin.ext (by simp only [last, vm1] at h ⊢; omega)
            · simp only [last] at h1; omega
            · left; exact Fin.ext h2
          · rintro (rfl | rfl)
            · right; right; right; exact ⟨rfl, rfl⟩
            · right; left; change m - 1 + 1 = m; omega
        by_cases hmem : u = v0 ∨ u = vm1
        · exact (hu.2.mp (hadj_last.mpr hmem)) ⟨hlastA, hu_iff.mpr (Or.inr hmem)⟩
        · have huNotA : u ∉ (A : Set (Fin (m + 1))) := by
            rw [hu_iff]
            rintro (rfl | h)
            · exact hu.1 rfl
            · exact hmem h
          exact hmem (hadj_last.mp (hu.2.mpr fun h ↦ huNotA h.2))
      let e : Fin m ≃ { u : Fin (m + 1) // u ≠ last } :=
        { toFun := fun i ↦ ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, fun h ↦
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)⟩
          invFun := fun u ↦ ⟨u.1.val, by
            have := u.1.isLt
            have hne : u.1.val ≠ m := fun h ↦ u.2 (Fin.ext h)
            omega⟩
          left_inv := fun i ↦ Fin.ext rfl
          right_inv := fun u ↦ Subtype.ext (Fin.ext rfl) }
      have hiso_g : SimpleGraph.cycleGraph m ≃g G₁.induce { u : Fin (m + 1) | u ≠ last } :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j
            change G₁.Adj (e i).1 (e j).1 ↔ (SimpleGraph.cycleGraph m).Adj i j
            rw [subgraphCompl_adj, hadj_c]
            have hadj_m : (SimpleGraph.cycleGraph m).Adj i j ↔
                (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
                  (i.val = 0 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = 0)) := by
              obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
              by_cases hk : 3 ≤ k
              · simpa using cycleGraph_adj_val hk i j
              · have hk2 : k = 2 := by omega
                subst hk2
                rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]
                have hi := i.isLt; have hj := j.isLt
                constructor
                · intro hne; have : i.val ≠ j.val := fun h ↦ hne (Fin.ext h); omega
                · intro h heq; rw [heq] at h; omega
            rw [hadj_m]
            have hvi : (e i).1.val = i.val := rfl
            have hvj : (e j).1.val = j.val := rfl
            simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
              hvi, hvj, last, v0, vm1]
            have hi := i.isLt; have hj := j.isLt
            omega }
      have hsc_ind : scNumber (G₁.induce { u : Fin (m + 1) | u ≠ last }) ≤ m - 2 := by
        rw [← scNumber_iso_eq hiso_g]; exact hIH
      obtain ⟨S', hS', hS'card⟩ :=
        exists_isSCSystem_card_eq (G₁.induce { u : Fin (m + 1) | u ≠ last })
      have hS₁ := isSCSystem_of_isolated hiso hS'
      have hsc1 : scNumber G₁ ≤ m - 2 := by
        calc scNumber G₁ ≤ (S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              scNumber_le_card hS₁
          _ ≤ S'.card := Finset.card_image_le
          _ = scNumber (G₁.induce { u : Fin (m + 1) | u ≠ last }) := hS'card
          _ ≤ m - 2 := hsc_ind
      have hC : SimpleGraph.cycleGraph (m + 1) = subgraphCompl G₁ (A : Set (Fin (m + 1))) :=
        (subgraphCompl_subgraphCompl _ _).symm
      rw [hC]
      calc scNumber (subgraphCompl G₁ (A : Set (Fin (m + 1)))) ≤ scNumber G₁ + 1 :=
            scNumber_subgraphCompl_le G₁ A
        _ ≤ m + 1 - 2 := by omega

/-- **Table 1 — Cycle Graph (`main.tex:197`)**: Lower bound $n - 2 \le mr(C_n, \mathbb{F}_2)$ for
all `n ≥ 3`, proved via the unit-lower-triangular `(n - 2) × (n - 2)` submatrix on rows
`0..n-3` and columns `1..n-2`. -/
private lemma le_minRank_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ (SimpleGraph.cycleGraph n).minRank (ZMod 2) := by
  classical
  rw [SimpleGraph.le_minRank_iff]
  intro M hM
  obtain ⟨d, rfl⟩ := (mem_symmPattern_zmod2_iff (SimpleGraph.cycleGraph n)).mp hM
  let k := n - 2
  let f : Fin k → Fin n := fun i ↦ ⟨i.val, by omega⟩
  let g : Fin k → Fin n := fun j ↦ ⟨j.val + 1, by omega⟩
  let N : Matrix (Fin k) (Fin k) (ZMod 2) :=
    ((SimpleGraph.cycleGraph n).adjMatrix (ZMod 2) + Matrix.diagonal d).submatrix f g
  have htri : N.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
    simp only [N, Matrix.submatrix_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, f, g]
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; have h' : i.val = j.val + 1 := congrArg Fin.val h; omega
    have hnotadj : ¬ (SimpleGraph.cycleGraph n).Adj ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      by_cases hm : 3 ≤ m
      · rw [cycleGraph_adj_val hm]
        change ¬ (i.val + 1 = j.val + 1 ∨ (j.val + 1) + 1 = i.val ∨
          (i.val = 0 ∧ j.val + 1 = m) ∨ (i.val = m ∧ j.val + 1 = 0))
        have hi := i.isLt; have hj := j.isLt
        omega
      · have hm2 : m = 2 := by omega
        subst hm2
        have hi := i.isLt; have hj := j.isLt
        omega
    simp [hne, hnotadj]
  have hdiag : ∀ i : Fin k, N i i = 1 := by
    intro i
    simp only [N, Matrix.submatrix_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, f, g]
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have h' : i.val = i.val + 1 := congrArg Fin.val h; omega
    have hadj : (SimpleGraph.cycleGraph n).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      by_cases hm : 3 ≤ m
      · rw [cycleGraph_adj_val hm]; left; rfl
      · have hm2 : m = 2 := by omega
        subst hm2
        rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]
        exact hne
    simp [hne, hadj]
  have hdet : N.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular N htri]
    simp [hdiag]
  have hNrank : N.rank = k := by
    have hunit : IsUnit N.det := hdet ▸ isUnit_one
    have hinj : Function.Injective N.mulVecLin := by
      intro x y hxy
      have h1 : N⁻¹ *ᵥ (N *ᵥ x) = N⁻¹ *ᵥ (N *ᵥ y) := congrArg (N⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
    have hker : LinearMap.ker N.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hdim := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hdim
    simpa [Matrix.rank] using hdim
  have hle : N.rank ≤ ((SimpleGraph.cycleGraph n).adjMatrix (ZMod 2) + Matrix.diagonal d).rank := by
    let M₀ := (SimpleGraph.cycleGraph n).adjMatrix (ZMod 2) + Matrix.diagonal d
    have hg : Function.Injective g := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h
      simp only [g] at this
      omega)
    let pushG : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun x j ↦ if h : ∃ i : Fin k, g i = j then x h.choose else 0
        map_add' := fun x y ↦ by
          ext j
          by_cases h : ∃ i : Fin k, g i = j <;> simp [h]
        map_smul' := fun c x ↦ by
          ext j
          by_cases h : ∃ i : Fin k, g i = j <;> simp [h] }
    let pullF : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      { toFun := fun y i ↦ y (f i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : N.mulVecLin = pullF.comp (M₀.mulVecLin.comp pushG) := by
      apply LinearMap.ext
      intro x
      ext i
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, pullF, pushG, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply]
      have himg : ∑ j ∈ Finset.univ.image g, M₀ (f i) j *
          (if h : ∃ a : Fin k, g a = j then x h.choose else 0) =
          ∑ a : Fin k, M₀ (f i) (g a) * x a := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hg h)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hex : ∃ t : Fin k, g t = g a := ⟨a, rfl⟩
        have hch : hex.choose = a := hg hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
      rw [← himg]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
      have hno : ¬ ∃ t : Fin k, g t = j := by
        rintro ⟨t, rfl⟩; exact hnot (Finset.mem_image_of_mem g (Finset.mem_univ t))
      simp [hno]
    rw [Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp]
    have hle_range : Submodule.map M₀.mulVecLin (LinearMap.range pushG) ≤
        LinearMap.range M₀.mulVecLin := by
      rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
    calc Module.finrank (ZMod 2)
          (Submodule.map pullF (Submodule.map M₀.mulVecLin (LinearMap.range pushG)))
        ≤ Module.finrank (ZMod 2) (Submodule.map M₀.mulVecLin (LinearMap.range pushG)) :=
          Submodule.finrank_map_le _ _
      _ ≤ Module.finrank (ZMod 2) (LinearMap.range M₀.mulVecLin) :=
          Submodule.finrank_mono hle_range
  omega

/-- **Table 1 — Cycle Graph (`main.tex:197`)**: For all `n ≥ 3`, $\mathbb{c}_2(C_n) = n - 2$. -/
theorem scNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    scNumber (SimpleGraph.cycleGraph n) = n - 2 := by
  have h1 := scNumber_cycleGraph_le hn
  have h2 := (le_minRank_cycleGraph hn).trans (minRank_le_scNumber (SimpleGraph.cycleGraph n))
  omega

/-- **Table 1 — Tree Graph Counterexample (`main.tex:199`)**: `SimpleGraph.pathGraph 3` is a tree
on `3` vertices with `scNumber = 2 > 3 - 2`, refuting the unqualified Table 1 bound
$\mathbb{c}_2(T) \le n - 2$ for arbitrary trees. -/
theorem exists_isTree_scNumber_gt_card_sub_two :
    ∃ (G : SimpleGraph (Fin 3)), G.IsTree ∧ Fintype.card (Fin 3) - 2 < scNumber G := by
  refine ⟨SimpleGraph.pathGraph 3, ?_, ?_⟩
  · exact SimpleGraph.isTree_pathGraph.mpr (by decide)
  · rw [scNumber_pathGraph (by omega)]
    simp

/-- Classical neighbor count avoiding `DecidableRel` dependencies in inductive hypotheses. -/
private noncomputable def degCard {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w ↦ T.Adj v w).card

/-- Helper: every finite tree `T` having a vertex `v` with at least `3` neighbors satisfies
`scNumber T ≤ n - 2`. -/
private lemma scNumber_le_card_sub_two_of_isTree_aux :
    ∀ n : ℕ, ∀ (V : Type _) [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree → (∃ v : V, 3 ≤ degCard T v) → scNumber T ≤ n - 2 := by
  intro n
  induction n with
  | zero =>
    intro V _ T hcard _ ⟨v, _⟩
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ m ih =>
    classical
    intro V _ T hcard htree ⟨v, hvdeg⟩
    have hvdeg' : 3 ≤ (Finset.univ.filter fun w ↦ T.Adj v w).card := by
      simpa [degCard] using hvdeg
    have hv_ge4 : 4 ≤ Fintype.card V := by
      have hnotmem : v ∉ (Finset.univ.filter fun w ↦ T.Adj v w) := by simp
      have hss : (Finset.univ.filter fun w ↦ T.Adj v w) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦
          hnotmem (h.symm ▸ Finset.mem_univ v)⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ] at hlt
      omega
    by_cases hstar : ∀ w : V, w ≠ v → T.Adj v w
    · let S : Finset (Finset V) := {Finset.univ, Finset.univ.erase v}
      have hne_set : (Finset.univ : Finset V) ≠ Finset.univ.erase v := by
        intro h
        have := Finset.ext_iff.mp h v
        simp at this
      have hsys : IsSCSystem T S := by
        rw [isSCSystem_iff]
        ext a b
        rw [scSystemGraph_insert (by simp [hne_set]), scSystemGraph_singleton]
        rw [subgraphCompl_adj, subgraphCompl_adj]
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ne_eq, not_false_eq_true, true_and, SimpleGraph.bot_adj, Finset.coe_univ,
            Set.mem_univ, and_self, not_true_eq_false, false_iff, Finset.mem_coe, Finset.mem_erase]
          by_cases hav : a = v
          · subst hav
            have hbv : b ≠ a := Ne.symm hab
            simp [hbv, hstar b hbv]
          · by_cases hbv : b = v
            · subst hbv
              simp [hav, (hstar a hav).symm]
            · have hnotadj : ¬ T.Adj a b := by
                intro hadj
                have hwa : T.Adj v a := hstar a hav
                have hwb : T.Adj b v := (hstar b hbv).symm
                let p : T.Walk v v :=
                  SimpleGraph.Walk.cons hwa (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hwb
                    SimpleGraph.Walk.nil))
                have htrail : p.IsTrail := SimpleGraph.Walk.IsTrail.mk (by
                  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    List.nodup_nil, and_true, Sym2.eq_iff, hab, hav, hbv, Ne.symm hav,
                    Ne.symm hbv, not_false_eq_true, and_false, and_self])
                have hcyc : p.IsCycle :=
                  SimpleGraph.Walk.IsCycle.mk
                    (SimpleGraph.Walk.IsCircuit.mk htrail (by simp [p]))
                    (by simp [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      hab, hav, hbv])
                exact htree.isAcyclic p hcyc
              simp [hav, hbv, hnotadj]
      have hcardS : S.card = 2 := Finset.card_pair hne_set
      calc scNumber T ≤ S.card := scNumber_le_card hsys
        _ = 2 := hcardS
        _ ≤ m + 1 - 2 := by omega
    · push Not at hstar
      obtain ⟨w₀, hw₀ne, hw₀nadj⟩ := hstar
      have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
      obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ (fun x ↦ T.dist v x) hne_univ
      have hdist_w₀ : 2 ≤ T.dist v w₀ :=
        htree.connected.one_lt_dist_of_ne_of_not_adj hw₀ne.symm hw₀nadj
      have hdist_u : 2 ≤ T.dist v u := hdist_w₀.trans (humax w₀ (Finset.mem_univ w₀))
      have huv : u ≠ v := by
        rintro rfl; simp at hdist_u
      obtain ⟨p, hp_path, hp⟩ := htree.connected.exists_path_of_dist v u
      have hp_rev_len : 2 ≤ p.reverse.length := by
        rw [SimpleGraph.Walk.length_reverse, hp]; exact hdist_u
      have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp htree).2
      cases hpr : p.reverse with
      | nil => rw [hpr] at hp_rev_len; simp at hp_rev_len
      | cons hadj_uw q =>
        rename_i w
        have hwu_adj : T.Adj w u := hadj_uw.symm
        have hwv : w ≠ v := by
          intro hw
          subst hw
          exact (by omega : T.dist w u ≠ 1) (SimpleGraph.dist_eq_one_iff_adj.mpr hwu_adj)
        have hleaf : ∀ z : V, T.Adj u z → z = w := by
          intro z huz
          by_contra hzw
          have hpr_path : p.reverse.IsPath := hp_path.reverse
          rw [hpr] at hpr_path
          have hq_path : q.IsPath := hpr_path.of_cons
          have hu_notMem_q : u ∉ q.support := by
            have hnodup := hpr_path.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1
          by_cases hz_mem : z ∈ q.support
          · let qz : T.Walk z w := (q.takeUntil z hz_mem).reverse
            have hqz_path : qz.IsPath := (hq_path.takeUntil hz_mem).reverse
            have hu_notMem_qz : u ∉ qz.support := fun h ↦
              hu_notMem_q (SimpleGraph.Walk.support_takeUntil_subset_support q hz_mem
                (by simpa [qz] using h))
            have hlen_qz : 1 ≤ qz.length := by
              cases hqz_eq : qz with
              | nil => exact (hzw rfl).elim
              | cons _ _ => simp
            let p1 : T.Walk u w := SimpleGraph.Walk.cons huz qz
            have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.cons hqz_path hu_notMem_qz
            let p2 : T.Walk u w := SimpleGraph.Walk.cons hadj_uw SimpleGraph.Walk.nil
            have hp2 : p2.IsPath :=
              SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_uw.ne])
            have heq := (huniq u w).unique hp1 hp2
            have hlen_eq := congrArg SimpleGraph.Walk.length heq
            simp only [p1, p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen_eq
            omega
          · let pz : T.Walk v z := (SimpleGraph.Walk.cons huz.symm p.reverse).reverse
            have hpz : pz.IsPath := by
              refine SimpleGraph.Walk.IsPath.reverse ?_
              refine SimpleGraph.Walk.IsPath.cons hp_path.reverse ?_
              rw [hpr, SimpleGraph.Walk.support_cons, List.mem_cons]
              rintro (rfl | h)
              · exact huz.ne rfl
              · exact hz_mem h
            obtain ⟨rz, hrz_path, hrz⟩ := htree.connected.exists_path_of_dist v z
            have heq := (huniq v z).unique hpz hrz_path
            have hlen_z : T.dist v z = T.dist v u + 1 := by
              rw [← hrz, ← heq]
              simp [pz, hp]
            have hle := humax z (Finset.mem_univ z)
            omega
        let A : Finset V := {u, w}
        let T₁ := subgraphCompl T (A : Set V)
        have hiso : ∀ z : V, ¬ T₁.Adj u z := by
          intro z hz
          rw [subgraphCompl_adj] at hz
          by_cases hzw : z = w
          · subst hzw
            exact (hz.2.mp hadj_uw) ⟨by simp [A], by simp [A]⟩
          · have hnotadj : ¬ T.Adj u z := fun h ↦ hzw (hleaf z h)
            have hznotA : z ∉ (A : Set V) := by
              simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff, not_or]
              exact ⟨hz.1.symm, hzw⟩
            exact hnotadj (hz.2.mpr fun h ↦ hznotA h.2)
        let V' := { x : V // x ≠ u }
        let T' : SimpleGraph V' := T₁.induce { x : V | x ≠ u }
        have hT'_eq : T' = T.induce { x : V | x ≠ u } := by
          ext ⟨x, hx⟩ ⟨y, hy⟩
          change T₁.Adj x y ↔ T.Adj x y
          by_cases hxy : x = y
          · subst hxy; simp
          · exact subgraphCompl_adj_of_not_mem (by
              by_cases hxw : x = w
              · right
                have hyw : y ≠ w := fun h ↦ hxy (hxw.trans h.symm)
                simp [A, hy, hyw]
              · left; simp [A, hx, hxw])
        have hT'_tree : T'.IsTree := by
          rw [hT'_eq]
          refine ⟨?_, htree.isAcyclic.induce _⟩
          have : Nonempty V' := ⟨⟨v, huv.symm⟩⟩
          refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
          obtain ⟨r, hr, _⟩ := huniq x y
          have hu_not : u ∉ r.support := by
            intro hu_mem
            let h1 := r.takeUntil u hu_mem
            let h2 := r.dropUntil u hu_mem
            have hsplit : r = h1.append h2 := (r.take_spec hu_mem).symm
            have hnodup := hr.support_nodup
            rw [hsplit, SimpleGraph.Walk.support_append] at hnodup
            cases hrev : h1.reverse with
            | nil =>
              exact hx rfl
            | cons hadj1 q1 =>
              rename_i w1
              have hw1 : w1 = w := hleaf w1 hadj1
              subst w1
              cases h2eq : h2 with
              | nil =>
                exact hy rfl
              | cons hadj2 q2 =>
                rename_i w2
                have hw2 : w2 = w := hleaf w2 hadj2
                subst w2
                have hmem1 : w ∈ h1.support := by
                  have hsupp := congrArg SimpleGraph.Walk.support hrev
                  rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons] at hsupp
                  have : w ∈ h1.support.reverse := by
                    rw [hsupp]
                    exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q1)
                  exact List.mem_reverse.mp this
                have hmem2 : w ∈ h2.support.tail := by
                  rw [h2eq, SimpleGraph.Walk.support_cons, List.tail_cons]
                  exact SimpleGraph.Walk.start_mem_support q2
                exact (List.nodup_append.mp hnodup).2.2 w hmem1 w hmem2 rfl
          exact ⟨r.induce { x : V | x ≠ u } (fun z hz hzu ↦ hu_not (hzu ▸ hz))⟩
        have hv_deg' : 3 ≤ degCard T' ⟨v, huv.symm⟩ := by
          rw [hT'_eq]
          have hcard_nb :
              degCard (T.induce { x : V | x ≠ u }) ⟨v, huv.symm⟩ =
                (Finset.univ.filter fun x : V ↦ T.Adj v x).card := by
            unfold degCard
            refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact hy
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hxu : x ≠ u := by
                rintro rfl
                exact hwv (hleaf v hx.symm).symm
              exact ⟨⟨x, hxu⟩, by simpa using hx, rfl⟩
          rw [hcard_nb]
          exact hvdeg'
        have hcard' : Fintype.card V' = m := by
          have h1 : Fintype.card { x : V // x = u } = 1 := Fintype.card_ofSubsingleton ⟨u, rfl⟩
          have h2 := Fintype.card_subtype_compl (fun x : V ↦ x = u)
          change Fintype.card V' = Fintype.card V - Fintype.card { x : V // x = u } at h2
          omega
        have hIH := ih V' T' hcard' hT'_tree ⟨⟨v, huv.symm⟩, hv_deg'⟩
        obtain ⟨S', hS', hS'card⟩ := exists_isSCSystem_card_eq T'
        have hS₁ := isSCSystem_of_isolated hiso hS'
        have hsc1 : scNumber T₁ ≤ m - 2 := by
          calc scNumber T₁ ≤ (S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                scNumber_le_card hS₁
            _ ≤ S'.card := Finset.card_image_le
            _ = scNumber T' := hS'card
            _ ≤ m - 2 := hIH
        have hT : T = subgraphCompl T₁ (A : Set V) := (subgraphCompl_subgraphCompl _ _).symm
        rw [hT]
        calc scNumber (subgraphCompl T₁ (A : Set V)) ≤ scNumber T₁ + 1 :=
              scNumber_subgraphCompl_le T₁ A
          _ ≤ m + 1 - 2 := by omega

/-- **Table 1 — Sharp Repair for Trees (`main.tex:199`)**: Every non-path finite tree `T`
(equivalently, every finite tree with a vertex of degree `≥ 3`) satisfies
$\mathbb{c}_2(T) \le n - 2$. -/
theorem scNumber_le_card_sub_two_of_isTree_of_exists_degree_ge_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (htree : T.IsTree) (hdeg : ∃ v : V, 3 ≤ T.degree v) :
    scNumber T ≤ Fintype.card V - 2 := by
  classical
  refine scNumber_le_card_sub_two_of_isTree_aux (Fintype.card V) V T rfl htree ?_
  obtain ⟨v, hv⟩ := hdeg
  refine ⟨v, ?_⟩
  have hcard : degCard T v = T.degree v := by
    rw [degCard, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  omega

end Papers.arxiv_2308_13700
