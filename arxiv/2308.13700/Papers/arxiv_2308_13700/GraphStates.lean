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

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2308_13700.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Graph State Algebra, Local Complementation, and $Z$-Measurements

Formalizes Section 2 of `arXiv:2308.13700` (`main.tex:85-95`):

- **Controlled-$Z$ algebra (`main.tex:87-88`)**: `czGate_symm`, `czGate_mul_self`, `czGate_comm`,
  `czGate_mulVec_graphState`, and the product formula `graphState_eq_prod_czGate_plusState`.
- **Unit normalization and stabilizers (`main.tex:90, 304`)**: `norm_plusState`,
  `norm_graphState`, and `graphState_stabilizer`.
- **Local complementation unitary equivalence (`main.tex:90`, Hein–Eisert–Briegel 2004)**:
  `lcUnitary` and `lcUnitary_mulVec_graphState`.
- **$Z$-basis vertex removal (`main.tex:90`)**: `zMeasure_graphState`.
-/

public section

namespace Papers.arxiv_2308_13700

open scoped Matrix

/-- Helper: `signVal (b ⬝ᵥ x)` equals `(-1) ^ #{u | b u = true ∧ x u = true}`. -/
private lemma signVal_dotProduct_eq_neg_one_pow {ι : Type*} [Fintype ι] (b x : ι → Bool) :
    (Cslib.BitString.signVal (b ⬝ᵥ x) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun u : ι ↦ b u = true ∧ x u = true).card := by
  classical
  rw [Cslib.BitString.signVal_eq_neg_one_pow]
  push_cast
  have hdot : ∀ s : Finset ι,
      (-1 : ℂ) ^ (∑ u ∈ s, (b u * x u)).toNat =
        (-1 : ℂ) ^ (s.filter fun u ↦ b u = true ∧ x u = true).card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty]
      change (-1 : ℂ) ^ Bool.toNat false = 1
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      have hxor : ∀ p q : Bool, (p + q) = (p ^^ q) := fun _ _ ↦ rfl
      rw [hxor, Cslib.BitString.neg_one_pow_toNat_xor, ih]
      by_cases hcond : b a = true ∧ x a = true
      · have hnot : a ∉ s.filter fun u ↦ b u = true ∧ x u = true := fun h ↦
          ha (Finset.mem_filter.mp h).1
        have hmul : (b a * x a) = true := by rw [hcond.1, hcond.2]; rfl
        rw [hmul]
        simp only [hcond, and_self, ↓reduceIte, Finset.card_insert_of_notMem hnot, pow_succ,
          Bool.toNat_true]
        ring
      · simp only [hcond, ↓reduceIte]
        have hmul : (b a * x a) = false := by
          cases hba : b a
          · rfl
          · cases hxa : x a
            · rfl
            · exact (hcond ⟨hba, hxa⟩).elim
        rw [hmul]; simp
  simpa [dotProduct] using hdot Finset.univ

variable {V : Type*}

/-- `czGate` is symmetric in its two qubits (`CZ_{ab} = CZ_{ba}`, `main.tex:88`). -/
theorem czGate_symm (u v : V) : czGate u v = czGate v u := by
  classical
  ext x y
  rw [czGate_apply, czGate_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hcond : (u ≠ v ∧ x u = true ∧ x v = true) ↔ (v ≠ u ∧ x v = true ∧ x u = true) := by
      constructor <;> rintro ⟨hne, h1, h2⟩ <;> exact ⟨hne.symm, h2, h1⟩
    simp only [hcond]
  · simp [hxy]

/-- Applying `czGate u v` twice is the identity (`CZ^2 = I`, `main.tex:88`). -/
@[simp]
theorem czGate_mul_self [Fintype V] [DecidableEq V] (u v : V) : czGate u v * czGate u v = 1 := by
  rw [czGate_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  split_ifs <;> norm_num

/-- Controlled-$Z$ gates commute with each other (`main.tex:88`). -/
theorem czGate_comm [Fintype V] [DecidableEq V] (u v a b : V) :
    czGate u v * czGate a b = czGate a b * czGate u v := by
  rw [czGate_eq_diagonal, czGate_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

/-- `graphPhase G x` takes values in `{1, -1}` so its square is `1`. -/
theorem graphPhase_mul_self [Fintype V] (G : SimpleGraph V) (x : V → Bool) :
    graphPhase G x * graphPhase G x = 1 := by
  classical
  rw [graphPhase_eq, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Norm of `graphPhase G x` is `1`. -/
@[simp]
theorem norm_graphPhase [Fintype V] (G : SimpleGraph V) (x : V → Bool) :
    ‖graphPhase G x‖ = 1 := by
  classical
  rw [graphPhase_eq]
  simp

/-- `plusState V` is a unit vector (`‖|+⟩^⊗V‖ = 1`). -/
theorem norm_plusState [Fintype V] [DecidableEq V] : ‖plusState V‖ = 1 := by
  have hsq : ‖plusState V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_bool]
    have hpow : ((Real.sqrt 2)⁻¹ ^ Fintype.card V) ^ 2 = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        inv_pow]
    rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
    have hne : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (plusState V)]

/-- Every graph state `|G⟩` is a unit vector (`‖|G⟩‖ = 1`). -/
theorem norm_graphState [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ‖graphState G‖ = 1 := by
  have hsq : ‖graphState G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : V → Bool, ‖(graphState G).ofLp x‖ ^ 2 =
        ∑ x : V → Bool, ‖(plusState V).ofLp x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [graphState_apply, plusState_apply, norm_mul, norm_graphPhase, one_mul]
    rw [hsum, ← EuclideanSpace.norm_sq_eq, norm_plusState, one_pow]
  nlinarith [norm_nonneg (graphState G)]

/-- `graphPhase (⊥ : SimpleGraph V) x = 1`. -/
@[simp]
theorem graphPhase_bot [Fintype V] (x : V → Bool) :
    graphPhase (⊥ : SimpleGraph V) x = 1 := by
  classical
  rw [graphPhase_eq]
  refine (congrArg ((-1 : ℂ) ^ ·) ?_).trans (pow_zero _)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he _
  simp at he

/-- The graph state of the empty graph `⊥` is `plusState V`. -/
@[simp]
theorem graphState_bot [Fintype V] : graphState (⊥ : SimpleGraph V) = plusState V := by
  ext x
  rw [graphState_apply, plusState_apply, graphPhase_bot, one_mul]

/-- Applying `czGate u v` to `graphState G` produces `graphState (toggleEdge G u v)`
(`main.tex:87-90`). -/
theorem czGate_mulVec_graphState [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    czGate u v *ᵥ (graphState G).ofLp = (graphState (toggleEdge G u v)).ofLp := by
  classical
  ext x
  rw [czGate_eq_diagonal, Matrix.mulVec_diagonal, graphState_apply, graphState_apply, ← mul_assoc]
  congr 1
  by_cases huv : u = v
  · subst huv
    rw [toggleEdge_self]
    simp
  · rw [graphPhase_eq, graphPhase_eq]
    have hsym_mem : ∀ e : Sym2 V, e ∈ (toggleEdge G u v).edgeFinset ↔
        (e ∈ G.edgeFinset ↔ e ≠ s(u, v)) := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, toggleEdge_adj]
        by_cases hab : a = b
        · subst hab
          have hs : s(a, a) ≠ s(u, v) := fun h ↦
            huv (by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
          simp [hs]
        · simp only [hab, ne_eq, not_false_eq_true, true_and, Sym2.eq_iff]
    let fG := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, x w = true
    let fT := (toggleEdge G u v).edgeFinset.filter fun e ↦ ∀ w ∈ e, x w = true
    by_cases hxu : x u = true ∧ x v = true
    · have hall : ∀ w ∈ s(u, v), x w = true := by
        intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> tauto
      by_cases hadj : G.Adj u v
      · have hmem : s(u, v) ∈ fG := Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hall⟩
        have hrel : fT = fG.erase s(u, v) := by
          ext e
          simp only [fT, fG, Finset.mem_filter, Finset.mem_erase, hsym_mem]
          by_cases he : e = s(u, v)
          · subst he
            have hG : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
            simp [hG]
          · simp [he]
        change (if u ≠ v ∧ x u = true ∧ x v = true then (-1 : ℂ) else 1) * (-1 : ℂ) ^ fG.card =
          (-1 : ℂ) ^ fT.card
        rw [hrel, Finset.card_erase_of_mem hmem]
        have hpos : 1 ≤ fG.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
        have h1 : fG.card = (fG.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        simp only [huv, ne_eq, not_false_eq_true, hxu.1, hxu.2, and_self, ↓reduceIte]
        conv_lhs => rw [h1, pow_succ]
        ring
      · have hnot : s(u, v) ∉ fG := fun h ↦
          hadj (G.mem_edgeFinset.mp (Finset.mem_filter.mp h).1)
        have hrel : fT = insert s(u, v) fG := by
          ext e
          simp only [fT, fG, Finset.mem_filter, Finset.mem_insert, hsym_mem]
          by_cases he : e = s(u, v)
          · subst he; simp [hadj, hall]
          · simp [he]
        change (if u ≠ v ∧ x u = true ∧ x v = true then (-1 : ℂ) else 1) * (-1 : ℂ) ^ fG.card =
          (-1 : ℂ) ^ fT.card
        rw [hrel, Finset.card_insert_of_notMem hnot, pow_succ]
        simp only [huv, ne_eq, not_false_eq_true, hxu.1, hxu.2, and_self, ↓reduceIte]
        ring
    · have hnot_all : ¬ ∀ w ∈ s(u, v), x w = true := fun h ↦
        hxu ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩
      have hrel : fT = fG := by
        ext e
        simp only [fT, fG, Finset.mem_filter, hsym_mem]
        by_cases he : e = s(u, v)
        · subst he; simp only [hnot_all, and_false]
        · simp [he]
      have hcond : ¬ (u ≠ v ∧ x u = true ∧ x v = true) := fun h ↦ hxu h.2
      change (if u ≠ v ∧ x u = true ∧ x v = true then (-1 : ℂ) else 1) * (-1 : ℂ) ^ fG.card =
        (-1 : ℂ) ^ fT.card
      simp only [hcond, ↓reduceIte, one_mul, hrel]

/-- Edge-indexed controlled-$Z$ gate on an unordered pair `e : Sym2 V`. -/
noncomputable def czEdgeGate (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨czGate, czGate_symm⟩ e

/-- **Graph State Product Formula (`main.tex:87`)**:
$|G\rangle = \left(\prod_{\{a,b\} \in E(G)} CZ_{ab}\right) |+\rangle^{\otimes |V|}$. -/
theorem graphState_eq_prod_czGate_plusState [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (graphState G).ofLp =
      (G.edgeFinset.toList.foldl (fun M e ↦ czEdgeGate e * M) 1) *ᵥ (plusState V).ofLp := by
  classical
  suffices ∀ (L : List (Sym2 V)) (H : SimpleGraph V),
      (L.foldl (fun M e ↦ czEdgeGate e * M) 1) *ᵥ (graphState H).ofLp =
        (graphState (L.foldl (fun K e ↦ Sym2.lift ⟨toggleEdge K, toggleEdge_symm K⟩ e) H)).ofLp by
    have hfold_graph :
        G.edgeFinset.toList.foldl
            (fun K e ↦ Sym2.lift ⟨toggleEdge K, toggleEdge_symm K⟩ e) ⊥ = G := by
      have hstep : ∀ (L : List (Sym2 V)), L.Nodup → (∀ e ∈ L, ¬ e.IsDiag) →
          ∀ u v : V,
            (L.foldl (fun K e ↦ Sym2.lift ⟨toggleEdge K, toggleEdge_symm K⟩ e) ⊥).Adj u v ↔
              s(u, v) ∈ L := by
        intro L
        induction L using List.reverseRecOn with
        | nil => intro _ _ u v; simp
        | append_singleton L e ih =>
          intro hnod hnd u v
          rw [List.nodup_append] at hnod
          have he_nd : ¬ e.IsDiag := hnd e (by simp)
          have hL_nd : ∀ e' ∈ L, ¬ e'.IsDiag := fun e' he' ↦ hnd e' (by simp [he'])
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he_nd
            change (toggleEdge _ a b).Adj u v ↔ s(u, v) ∈ L ++ [s(a, b)]
            rw [toggleEdge_adj, ih hnod.1 hL_nd, List.mem_append, List.mem_singleton]
            by_cases huv : u = v
            · subst huv
              have hnotL : s(u, u) ∉ L := fun hm ↦ hL_nd _ hm (Sym2.mk_isDiag_iff.mpr rfl)
              have hne : s(u, u) ≠ s(a, b) := fun h ↦
                hab (by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
              simp [hnotL, hne]
            · simp only [huv, ne_eq, not_false_eq_true, true_and]
              have hnot_in : s(a, b) ∉ L := fun hm ↦
                hnod.2.2 s(a, b) hm s(a, b) (by simp) rfl
              by_cases heq : s(u, v) = s(a, b)
              · rw [heq]
                have hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := Sym2.eq_iff.mp heq
                simp [hpair, hnot_in]
              · have hpair : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := fun h ↦
                  heq (Sym2.eq_iff.mpr h)
                simp [hpair, heq]
      ext u v
      rw [hstep G.edgeFinset.toList G.edgeFinset.nodup_toList
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_toList.mp he)))]
      simp
    have h := this G.edgeFinset.toList ⊥
    rw [graphState_bot, hfold_graph] at h
    exact h.symm
  intro L
  induction L using List.reverseRecOn with
  | nil => intro H; simp
  | append_singleton L e ih =>
    intro H
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← Matrix.mulVec_mulVec, ih H]
    induction e using Sym2.ind with
    | _ a b => exact czGate_mulVec_graphState _ a b

/-- Helper: count of edges containing `v` with all endpoints `true` under `y`. -/
private lemma card_edges_mem_v_true [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (y : V → Bool) :
    ((G.edgeFinset.filter fun e ↦ v ∈ e).filter fun e ↦ ∀ w ∈ e, y w = true).card =
      if y v = true then ((G.neighborFinset v).filter fun u ↦ y u = true).card else 0 := by
  cases hyv : y v
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hall
    exact Bool.false_ne_true (hyv ▸ hall v (Finset.mem_filter.mp he).2)
  · simp only [↓reduceIte]
    refine (Finset.card_bij (fun (u : V) _ ↦ s(v, u)) ?_ ?_ ?_).symm
    · intro u hu
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨⟨hu.1, Sym2.mem_mk_left v u⟩, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hyv
      · exact hu.2
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact (hu₂.1.ne h1).elim
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp he.1.2
      refine ⟨u, ?_, rfl⟩
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨he.1.1, he.2 u (Sym2.mem_mk_right v u)⟩

/-- Helper: flipping bit `v` in `x : V → Bool` multiplies `graphPhase G x` by
`(-1) ^ #{u ∈ N_G(v) | x u = true}`. -/
private lemma graphPhase_add_single [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (x : V → Bool) :
    graphPhase G (x + Pi.single v true) =
      (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ x) : ℂ) * graphPhase G x := by
  let x' : V → Bool := x + Pi.single v true
  let E_in := G.edgeFinset.filter fun e ↦ v ∈ e
  let E_out := G.edgeFinset.filter fun e ↦ v ∉ e
  have hdisj : Disjoint E_in E_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : E_in ∪ E_out = G.edgeFinset := Finset.filter_union_filter_not_eq _ _
  have hsplit : ∀ y : V → Bool,
      graphPhase G y =
        (-1 : ℂ) ^ (E_in.filter fun e ↦ ∀ w ∈ e, y w = true).card *
        (-1 : ℂ) ^ (E_out.filter fun e ↦ ∀ w ∈ e, y w = true).card := by
    intro y
    rw [graphPhase_eq, ← pow_add, ← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj)),
      ← Finset.filter_union, hunion]
  have hout : (E_out.filter fun e ↦ ∀ w ∈ e, x' w = true) =
      (E_out.filter fun e ↦ ∀ w ∈ e, x w = true) := by
    refine Finset.filter_congr fun e he ↦ ?_
    have hv_not : v ∉ e := (Finset.mem_filter.mp he).2
    refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_
    have hwv : w ≠ v := fun h ↦ hv_not (h ▸ hw)
    simp [x', Pi.single_eq_of_ne hwv]
  have hsign : (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ x) : ℂ) =
      (-1 : ℂ) ^ ((G.neighborFinset v).filter fun u ↦ x u = true).card := by
    rw [signVal_dotProduct_eq_neg_one_pow]
    congr 2
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  have hnb_eq : ((G.neighborFinset v).filter fun u ↦ x' u = true) =
      ((G.neighborFinset v).filter fun u ↦ x u = true) := by
    refine Finset.filter_congr fun u hu ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hu
    have huv : u ≠ v := hu.ne.symm
    simp [x', Pi.single_eq_of_ne huv]
  change graphPhase G x' = _
  rw [hsplit x', hsplit x, hout, card_edges_mem_v_true, card_edges_mem_v_true, hnb_eq, hsign]
  have hflip : x' v = !x v := by
    simp only [x', Pi.add_apply, Pi.single_eq_same]
    cases x v <;> rfl
  rw [hflip]
  cases hxv : x v
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul, ← mul_assoc]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num

/-- **Graph State Stabilizer Identity (`main.tex:90, 304`)**:
For every vertex `v`, the graph state stabilizer $K_v = X_v \prod_{u \in N_G(v)} Z_u$ fixes
$|G\rangle$. -/
theorem graphState_stabilizer [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (Cslib.Quantum.pauliXPow (Pi.single v true) *
        Cslib.Quantum.pauliZPow fun u ↦ decide (G.Adj v u)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp := by
  ext y
  rw [← Matrix.mulVec_mulVec]
  have hZ : ∀ z : V → Bool,
      (Cslib.Quantum.pauliZPow (fun u ↦ decide (G.Adj v u)) *ᵥ (graphState G).ofLp) z =
        (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ z) : ℂ) *
          (graphState G).ofLp z := by
    intro z
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pauliZPow_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; simp [hwz.symm]
    · intro hm; exact (hm (Finset.mem_univ z)).elim
  have hX : ∀ f : (V → Bool) → ℂ,
      (Cslib.Quantum.pauliXPow (Pi.single v true) *ᵥ f) y = f (y + Pi.single v true) := by
    intro f
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pauliXPow_apply]
    rw [Finset.sum_eq_single (y + Pi.single v true)]
    · simp
    · intro w _ hw; simp [hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hX, hZ, graphState_apply, graphState_apply, graphPhase_add_single]
  have hdot_eq : (fun u ↦ decide (G.Adj v u)) ⬝ᵥ (y + Pi.single v true) =
      (fun u ↦ decide (G.Adj v u)) ⬝ᵥ y := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp; rfl
    · simp [Pi.single_eq_of_ne huv]
  rw [hdot_eq, ← mul_assoc, ← mul_assoc]
  have hsign_sq : (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ y) : ℂ) *
      (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ y) : ℂ) = 1 := by
    norm_cast
    exact Cslib.BitString.signVal_mul_self _
  rw [hsign_sq, one_mul]

/-- The local Clifford unitary implementing local complementation at `v`:
$U_{LC}(v) = \sqrt{-i X_v} \prod_{u \in N_G(v)} \mathrm{diag}(1, -i)_u$ (`main.tex:90`). -/
noncomputable def lcUnitary [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun y x ↦
    let phase : ℂ := (-Complex.I) ^ ((G.neighborFinset v).filter fun u ↦ x u = true).card
    if ∀ u : V, u ≠ v → y u = x u then
      if y v = x v then
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * phase
      else
        ((-Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) * phase
    else 0

/-- **Local Complementation Unitary Equivalence (`main.tex:90`, Hein–Eisert–Briegel 2004)**:
Applying the single-qubit Clifford unitary `lcUnitary G v` to `|G⟩` yields `|localCompl G v⟩`
up to the global phase `(1 - i) / √2`. -/
theorem lcUnitary_mulVec_graphState [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    lcUnitary G v *ᵥ (graphState G).ofLp =
      (((1 - Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) •
        (graphState (localCompl G v)).ofLp) := by
  classical
  ext y
  let y' : V → Bool := y + Pi.single v true
  have hy'_ne : y' ≠ y := by
    intro h
    have hv := congrFun h v
    simp only [y', Pi.add_apply, Pi.single_eq_same] at hv
    cases hyv : y v <;> simp [hyv] at hv
  have hsum : (lcUnitary G v *ᵥ (graphState G).ofLp) y =
      lcUnitary G v y y * (graphState G).ofLp y +
        lcUnitary G v y y' * (graphState G).ofLp y' := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ ({y, y'} : Finset (V → Bool)))]
    · rw [Finset.sum_pair hy'_ne.symm]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hdiff : ¬ ∀ u : V, u ≠ v → y u = x u := by
        intro hall
        by_cases hxv : x v = y v
        · apply hx.1; ext u
          by_cases huv : u = v
          · subst huv; exact hxv
          · exact (hall u huv).symm
        · apply hx.2; ext u
          by_cases huv : u = v
          · subst huv
            simp only [y', Pi.add_apply, Pi.single_eq_same]
            cases hy0 : y u <;> cases hx0 : x u
            · exact (hxv (hx0.trans hy0.symm)).elim
            · rfl
            · rfl
            · exact (hxv (hx0.trans hy0.symm)).elim
          · simp only [y', Pi.add_apply, Pi.single_eq_of_ne huv, add_zero]
            exact (hall u huv).symm
      simp [lcUnitary, hdiff]
  rw [hsum]
  let d : ℕ := ((G.neighborFinset v).filter fun u ↦ y u = true).card
  have hd_eq : ((G.neighborFinset v).filter fun u ↦ y' u = true).card = d := by
    congr 1
    refine Finset.filter_congr fun u hu ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hu
    have huv : u ≠ v := hu.ne.symm
    simp [y', Pi.single_eq_of_ne huv]
  have hU1 : lcUnitary G v y y = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ d := by
    simp [lcUnitary, d]
  have hU2 : lcUnitary G v y y' =
      ((-Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) * (-Complex.I) ^ d := by
    have hall : ∀ u : V, u ≠ v → y u = y' u := fun u huv ↦ by
      simp [y', Pi.single_eq_of_ne huv]
    have hne_v : y v ≠ y' v := by
      simp only [y', Pi.add_apply, Pi.single_eq_same]
      cases y v <;> decide
    simp only [lcUnitary, Matrix.of_apply, hne_v, ↓reduceIte, hd_eq]
    exact ite_eq_left_iff.mpr fun h ↦ (h hall).elim
  have hLC_phase : graphPhase (localCompl G v) y = (-1 : ℂ) ^ (d.choose 2) * graphPhase G y := by
    let S : Finset V := (G.neighborFinset v).filter fun u ↦ y u = true
    have hScard : S.card = d := rfl
    let A_G := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, y w = true
    let A_LC := (localCompl G v).edgeFinset.filter fun e ↦ ∀ w ∈ e, y w = true
    let K_S : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ S
    have hK_card : K_S.card = d.choose 2 := by
      rw [← hScard, ← Finset.card_powersetCard 2 S]
      refine Finset.card_bij (fun e _ ↦
          Sym2.lift ⟨fun a b ↦ ({a, b} : Finset V), fun a b ↦ Finset.pair_comm a b⟩ e) ?_ ?_ ?_
      · intro e he
        simp only [K_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := he.1
          change ({a, b} : Finset V) ∈ S.powersetCard 2
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hab⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw
          · rw [hw]; exact he.2 a (Sym2.mem_mk_left a b)
          · rw [hw]; exact he.2 b (Sym2.mem_mk_right a b)
      · intro e₁ he₁ e₂ he₂ heq
        simp only [K_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            change ({a₁, b₁} : Finset V) = {a₂, b₂} at heq
            have h1 : a₁ ∈ ({a₂, b₂} : Finset V) := heq ▸ Finset.mem_insert_self a₁ {b₁}
            have h2 : b₁ ∈ ({a₂, b₂} : Finset V) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            have hab₁ : a₁ ≠ b₁ := he₁.1
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hab₁ rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hab₁ rfl).elim
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
        refine ⟨s(a, b), ?_, rfl⟩
        simp only [K_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨hab, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with hw | hw
        · rw [hw]; exact hT.1 (Finset.mem_insert_self a {b})
        · rw [hw]; exact hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hsymm_diff : A_LC = symmDiff A_G K_S := by
      ext e
      simp only [A_LC, A_G, K_S, Finset.mem_symmDiff, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, localCompl_adj, SimpleGraph.top_adj]
        have hmemS : (∀ w ∈ s(a, b), w ∈ S) ↔
            (G.Adj v a ∧ y a = true) ∧ (G.Adj v b ∧ y b = true) := by
          constructor
          · intro h
            have ha := Finset.mem_filter.mp (h a (Sym2.mem_mk_left a b))
            have hb := Finset.mem_filter.mp (h b (Sym2.mem_mk_right a b))
            exact ⟨⟨(SimpleGraph.mem_neighborFinset G v a).mp ha.1, ha.2⟩,
              ⟨(SimpleGraph.mem_neighborFinset G v b).mp hb.1, hb.2⟩⟩
          · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ w hw
            rcases Sym2.mem_iff.mp hw with hw | hw
            · rw [hw]
              exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v a).mpr ha1, ha2⟩
            · rw [hw]
              exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v b).mpr hb1, hb2⟩
        have hyab : (∀ w ∈ s(a, b), y w = true) ↔ y a = true ∧ y b = true := by
          constructor
          · intro h; exact ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩
          · rintro ⟨ha, hb⟩ w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        rw [hmemS, hyab]
        by_cases hab : a = b
        · subst hab; simp
        · by_cases ha : y a = true <;> by_cases hb : y b = true <;>
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
            by_cases hG : G.Adj a b <;> simp [hab, ha, hb, hva, hvb, hG]
    have hcard_sd : A_LC.card + 2 * (A_G ∩ K_S).card = A_G.card + K_S.card := by
      rw [hsymm_diff]
      have h1 := Finset.card_sdiff_add_card_inter A_G K_S
      have h2 := Finset.card_sdiff_add_card_inter K_S A_G
      have h3 : (symmDiff A_G K_S).card = (A_G \ K_S).card + (K_S \ A_G).card := by
        rw [symmDiff_def]
        exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
      rw [Finset.inter_comm K_S A_G] at h2
      omega
    rw [graphPhase_eq, graphPhase_eq]
    change (-1 : ℂ) ^ A_LC.card = (-1 : ℂ) ^ d.choose 2 * (-1 : ℂ) ^ A_G.card
    rw [← hK_card, ← pow_add, add_comm K_S.card A_G.card, ← hcard_sd, pow_add, pow_mul]
    norm_num
  have hphase_y' : graphPhase G y' = (-1 : ℂ) ^ d * graphPhase G y := by
    have h := graphPhase_add_single G v y
    have hsign : (Cslib.BitString.signVal ((fun u ↦ decide (G.Adj v u)) ⬝ᵥ y) : ℂ) =
        (-1 : ℂ) ^ d := by
      rw [signVal_dotProduct_eq_neg_one_pow]
      congr 2; ext u; simp [SimpleGraph.mem_neighborFinset]
    rwa [hsign] at h
  have hmod4 : (-Complex.I) ^ d * (1 - Complex.I * (-1 : ℂ) ^ d) =
      (1 - Complex.I) * (-1 : ℂ) ^ (d.choose 2) := by
    have hper : ∀ k : ℕ, (k + 4).choose 2 % 2 = k.choose 2 % 2 := by
      intro k
      have h2 : 2 * (k + 4).choose 2 = 2 * (k.choose 2 + 4 * k + 6) := by
        rw [Nat.choose_two_right, Nat.choose_two_right, mul_add, mul_add,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 4)).two_dvd,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
        cases k with
        | zero => rfl
        | succ m =>
          have h1 : m + 1 + 4 - 1 = m + 4 := by omega
          have h2' : m + 1 - 1 = m := by omega
          rw [h1, h2']
          ring
      omega
    have h4 : ∀ k : ℕ,
        (-Complex.I) ^ (k + 4) * (1 - Complex.I * (-1 : ℂ) ^ (k + 4)) =
          (-Complex.I) ^ k * (1 - Complex.I * (-1 : ℂ) ^ k) := by
      intro k
      have hi4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
        calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
          _ = (-1 : ℂ) ^ 2 := by simp [Complex.I_sq]
          _ = 1 := by norm_num
      have hn4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
      rw [pow_add, hi4, mul_one, pow_add, hn4, mul_one]
    have hneg_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
      intro a b hab
      rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab, pow_add, pow_add, pow_mul, pow_mul]
      norm_num
    have hr : ∀ r < 4, (-Complex.I) ^ r * (1 - Complex.I * (-1 : ℂ) ^ r) =
        (1 - Complex.I) * (-1 : ℂ) ^ (r.choose 2) := by
      intro r hr
      interval_cases r <;> simp [Nat.choose] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hreduce : ∀ k : ℕ,
        (-Complex.I) ^ k * (1 - Complex.I * (-1 : ℂ) ^ k) =
          (1 - Complex.I) * (-1 : ℂ) ^ (k.choose 2) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < 4
        · exact hr k hk
        · have hlt : k - 4 < k := by omega
          have heq : k = (k - 4) + 4 := by omega
          rw [heq, h4, ih (k - 4) hlt]
          congr 1
          exact (hneg_mod _ _ (hper (k - 4))).symm
    exact hreduce d
  rw [hU1, hU2, graphState_apply, graphState_apply, Pi.smul_apply, smul_eq_mul,
    graphState_apply, hphase_y', hLC_phase]
  have hgoal : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ d *
        (graphPhase G y * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)) +
      -Complex.I * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ d *
        ((-1 : ℂ) ^ d * graphPhase G y * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((-Complex.I) ^ d * (1 - Complex.I * (-1 : ℂ) ^ d)) *
        (graphPhase G y * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)) := by ring
  rw [hgoal, hmod4]
  ring

/-- **$Z$-basis measurement removes vertex `v` (`main.tex:90`)**:
Projecting `|G⟩` onto computational basis state `b : Bool` on qubit `v` and renormalizing by `√2`
produces `Z^{b · N_G(v)} |G - v⟩` on the remaining vertices `{u : V // u ≠ v}`. -/
theorem zMeasure_graphState [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (b : Bool) (z : { u : V // u ≠ v } → Bool) :
    ((Real.sqrt 2 : ℝ) : ℂ) *
        (graphState G).ofLp (fun u ↦ if h : u = v then b else z ⟨u, h⟩) =
      (Cslib.Quantum.pauliZPow (fun u : { u : V // u ≠ v } ↦ b && decide (G.Adj v u.1)) *ᵥ
        (graphState (G.induce { u : V | u ≠ v })).ofLp) z := by
  classical
  let x : V → Bool := fun u ↦ if h : u = v then b else z ⟨u, h⟩
  have hZ : (Cslib.Quantum.pauliZPow (fun u : { u : V // u ≠ v } ↦ b && decide (G.Adj v u.1)) *ᵥ
      (graphState (G.induce { u : V | u ≠ v })).ofLp) z =
      (Cslib.BitString.signVal
        ((fun u : { u : V // u ≠ v } ↦ b && decide (G.Adj v u.1)) ⬝ᵥ z) : ℂ) *
        (graphState (G.induce { u : V | u ≠ v })).ofLp z := by
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pauliZPow_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro hm; exact (hm (Finset.mem_univ z)).elim
  rw [hZ, graphState_apply, graphState_apply]
  have hcard : Fintype.card V = Fintype.card { u : V // u ≠ v } + 1 := by
    have h1 : Fintype.card { u : V // u = v } = 1 := Fintype.card_ofSubsingleton ⟨v, rfl⟩
    have h2 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    change Fintype.card { u : V // u ≠ v } = Fintype.card V - Fintype.card { u : V // u = v } at h2
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hnorm : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) =
      (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card { u : V // u ≠ v } : ℝ) : ℂ) := by
    rw [hcard, pow_succ]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    push_cast
    field_simp [hne]
  let E_in := G.edgeFinset.filter fun e ↦ v ∈ e
  let E_out := G.edgeFinset.filter fun e ↦ v ∉ e
  have hdisj : Disjoint E_in E_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : E_in ∪ E_out = G.edgeFinset := Finset.filter_union_filter_not_eq _ _
  have hphase_split : graphPhase G x =
      (-1 : ℂ) ^ (E_in.filter fun e ↦ ∀ w ∈ e, x w = true).card *
      (-1 : ℂ) ^ (E_out.filter fun e ↦ ∀ w ∈ e, x w = true).card := by
    rw [graphPhase_eq, ← pow_add, ← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj)),
      ← Finset.filter_union, hunion]
  have hout_card : (E_out.filter fun e ↦ ∀ w ∈ e, x w = true).card =
      ((G.induce { u : V | u ≠ v }).edgeFinset.filter fun e ↦ ∀ w ∈ e, z w = true).card := by
    refine (Finset.card_bij (fun (e : Sym2 { u : V // u ≠ v }) _ ↦ e.map Subtype.val)
      ?_ ?_ ?_).symm
    · intro e he
      simp only [E_out, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨⟨he.1, ?_⟩, fun w hw ↦ ?_⟩
        · intro hv
          rcases Sym2.mem_iff.mp hv with h | h
          · exact a.2 h.symm
          · exact b.2 h.symm
        · rcases Sym2.mem_iff.mp hw with rfl | rfl
          · simpa [x, a.2] using he.2 a (Sym2.mem_mk_left a b)
          · simpa [x, b.2] using he.2 b (Sym2.mem_mk_right a b)
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      simp only [E_out, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v := fun h ↦ he.1.2 (h ▸ Sym2.mem_mk_left a b)
        have hb : b ≠ v := fun h ↦ he.1.2 (h ▸ Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨he.1.1, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · simpa [x, ha] using he.2 a (Sym2.mem_mk_left a b)
        · simpa [x, hb] using he.2 b (Sym2.mem_mk_right a b)
  have hin_eq : (-1 : ℂ) ^ (E_in.filter fun e ↦ ∀ w ∈ e, x w = true).card =
      (Cslib.BitString.signVal
        ((fun u : { u : V // u ≠ v } ↦ b && decide (G.Adj v u.1)) ⬝ᵥ z) : ℂ) := by
    rw [signVal_dotProduct_eq_neg_one_pow]
    congr 1
    refine (Finset.card_bij (fun (u : { u : V // u ≠ v }) _ ↦ s(v, u.1)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, SimpleGraph.mem_edgeFinset] at hu ⊢
      refine ⟨⟨hu.1.2, Sym2.mem_mk_left v u.1⟩, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · simpa [x] using hu.1.1
      · simpa [x, u.2] using hu.2
    · intro u₁ _ u₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact (u₂.2 h1.symm).elim
    · intro e he
      simp only [E_in, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp he.1.2
      have huv : u ≠ v := he.1.1.ne.symm
      refine ⟨⟨u, huv⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by simpa [x] using he.2 v (Sym2.mem_mk_left v u), he.1.1⟩,
        by simpa [x, huv] using he.2 u (Sym2.mem_mk_right v u)⟩
  have hphase_ind : graphPhase (G.induce { u : V | u ≠ v }) z =
      (-1 : ℂ) ^ (E_out.filter fun e ↦ ∀ w ∈ e, x w = true).card := by
    rw [graphPhase_eq]
    congr 1
    exact hout_card.symm
  change ((Real.sqrt 2 : ℝ) : ℂ) *
      (graphPhase G x * (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ)) =
    (Cslib.BitString.signVal
      ((fun u : { u : V // u ≠ v } ↦ b && decide (G.Adj v u.1)) ⬝ᵥ z) : ℂ) *
      (graphPhase (G.induce { u : V | u ≠ v }) z *
        (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card { u : V // u ≠ v } : ℝ) : ℂ))
  rw [hphase_split, hin_eq, ← hphase_ind, ← hnorm]
  ring

end Papers.arxiv_2308_13700
