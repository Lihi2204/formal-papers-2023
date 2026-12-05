module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.Defs

/-!
# Lattice Lightcones, Strip Factorization, and BGM Importance Sampling (Section 2)

This module formalizes the geometric and tensor-network strip decomposition underlying Algorithm 1
of Reyhaneh Aghaei Saem and Ali Hamed Moosavian,
*Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
(`arXiv:2301.11420`, `main.tex:106-143`):

* Degree and lightcone-volume bounds on 2D and 3D lattices (`main.tex:136-138`):
  `|B_L(v)| ≤ (2 L + 1)²` in 2D and `|B_L(v)| ≤ (2 L + 1)³` in 3D.
* Overlapping `4L`-wide strip partitions `{Aᵢ}, {Bⱼ}` and disjoint central bands `{Aᵢ⁰}, {Bⱼ⁰}`
  (`main.tex:116-118`).
* Tensor-product strip states `|Ψ_{Aᵢ}⟩, |Ψ_{Bⱼ}⟩` built from intrinsic local Trotterized
  Heisenberg operators and the exact strip factorization identity (`main.tex:131`).
* Bravyi–Gosset–Movassagh (BGM) importance sampling on the product of independent strip Born
  distributions, unbiasedness, unit second-moment bound, and Chebyshev tail bound
  `≤ 1 / (S (ε^{SSC})²)` (`main.tex:101, 138`).
-/

public section

open Set Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_11420

/-! ### 2D and 3D Lattice Degree and Lightcone Volume Bounds -/

/-- Every vertex of the 2D `m × m` square lattice has degree at most `4`. -/
theorem degree_gridGraph2D_le (m : ℕ) (v : Fin m × Fin m) : (gridGraph2D m).degree v ≤ 4 := by
  classical
  let s1 := Finset.univ.filter fun w : Fin m × Fin m ↦ w.1.val = v.1.val + 1 ∧ w.2 = v.2
  let s2 := Finset.univ.filter fun w : Fin m × Fin m ↦ v.1.val = w.1.val + 1 ∧ w.2 = v.2
  let s3 := Finset.univ.filter fun w : Fin m × Fin m ↦ w.1 = v.1 ∧ w.2.val = v.2.val + 1
  let s4 := Finset.univ.filter fun w : Fin m × Fin m ↦ w.1 = v.1 ∧ v.2.val = w.2.val + 1
  have hsub : (gridGraph2D m).neighborFinset v ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro w hw
    have hadj := (gridGraph2D_adj m v w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h1.symm, h2.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h1.symm, h2.symm⟩))
    · exact Or.inl (Or.inr ⟨h1.symm, h2.symm⟩)
    · exact Or.inr ⟨h1.symm, h2.symm⟩
  have hc1 : s1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s1, Finset.mem_filter] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.2.trans hb.2.2.symm)
  have hc2 : s2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s2, Finset.mem_filter] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.2.trans hb.2.2.symm)
  have hc3 : s3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s3, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.1.trans hb.2.1.symm) (Fin.ext (by omega))
  have hc4 : s4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s4, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.1.trans hb.2.1.symm) (Fin.ext (by omega))
  calc
    (gridGraph2D m).degree v = ((gridGraph2D m).neighborFinset v).card := rfl
    _ ≤ (s1 ∪ s2 ∪ s3 ∪ s4).card := Finset.card_le_card hsub
    _ ≤ s1.card + s2.card + s3.card + s4.card := by
      have h1 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
      have h2 := Finset.card_union_le (s1 ∪ s2) s3
      have h3 := Finset.card_union_le s1 s2
      omega
    _ ≤ 4 := by omega

/-- Every vertex of the 3D `m × m × m` cubic lattice has degree at most `6`. -/
theorem degree_gridGraph3D_le (m : ℕ) (v : Fin m × Fin m × Fin m) :
    (gridGraph3D m).degree v ≤ 6 := by
  classical
  let s1 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦ w.1.val = v.1.val + 1 ∧ w.2 = v.2
  let s2 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦ v.1.val = w.1.val + 1 ∧ w.2 = v.2
  let s3 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦
    w.1 = v.1 ∧ w.2.1.val = v.2.1.val + 1 ∧ w.2.2 = v.2.2
  let s4 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦
    w.1 = v.1 ∧ v.2.1.val = w.2.1.val + 1 ∧ w.2.2 = v.2.2
  let s5 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦
    w.1 = v.1 ∧ w.2.1 = v.2.1 ∧ w.2.2.val = v.2.2.val + 1
  let s6 := Finset.univ.filter fun w : Fin m × Fin m × Fin m ↦
    w.1 = v.1 ∧ w.2.1 = v.2.1 ∧ v.2.2.val = w.2.2.val + 1
  have hsub : (gridGraph3D m).neighborFinset v ⊆ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 := by
    intro w hw
    have hadj := (gridGraph3D_adj m v w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    simp only [s1, s2, s3, s4, s5, s6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases hadj with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h1.symm, h2.symm⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1.symm, h2.symm⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩))
    · exact Or.inl (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)
    · exact Or.inr ⟨h1.symm, h2.symm, h3.symm⟩
  have hcard1 (p : Fin m × Fin m × Fin m → Prop) [DecidablePred p]
      (h : ∀ a b, p a → p b → a = b) : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hc1 : s1.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hc2 : s2.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hc3 : s3.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (ha.1.trans hb.1.symm) (Prod.ext (Fin.ext (by omega)) (ha.2.2.trans hb.2.2.symm))
  have hc4 : s4.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (ha.1.trans hb.1.symm) (Prod.ext (Fin.ext (by omega)) (ha.2.2.trans hb.2.2.symm))
  have hc5 : s5.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (ha.1.trans hb.1.symm) (Prod.ext (ha.2.1.trans hb.2.1.symm) (Fin.ext (by omega)))
  have hc6 : s6.card ≤ 1 := hcard1 _ fun a b ha hb ↦
    Prod.ext (ha.1.trans hb.1.symm) (Prod.ext (ha.2.1.trans hb.2.1.symm) (Fin.ext (by omega)))
  calc
    (gridGraph3D m).degree v = ((gridGraph3D m).neighborFinset v).card := rfl
    _ ≤ (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6).card := Finset.card_le_card hsub
    _ ≤ s1.card + s2.card + s3.card + s4.card + s5.card + s6.card := by
      have h1 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
      have h2 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) s5
      have h3 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
      have h4 := Finset.card_union_le (s1 ∪ s2) s3
      have h5 := Finset.card_union_le s1 s2
      omega
    _ ≤ 6 := by omega

/-- Manhattan distance is a lower bound on graph distance in `gridGraph2D m`. -/
theorem manhattan_le_edist_gridGraph2D (m : ℕ) (u v : Fin m × Fin m) :
    ((Int.natAbs ((u.1.val : ℤ) - v.1.val) + Int.natAbs ((u.2.val : ℤ) - v.2.val) : ℕ) : ℕ∞) ≤
      (gridGraph2D m).edist u v := by
  have hwalk : ∀ {a b : Fin m × Fin m} (p : (gridGraph2D m).Walk a b),
      Int.natAbs ((a.1.val : ℤ) - b.1.val) + Int.natAbs ((a.2.val : ℤ) - b.2.val) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hstep : Int.natAbs ((x.1.val : ℤ) - y.1.val) +
          Int.natAbs ((x.2.val : ℤ) - y.2.val) = 1 := by
        rcases (gridGraph2D_adj m x y).mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h2, h1] <;> omega
      have ht1 : Int.natAbs ((x.1.val : ℤ) - z.1.val) ≤
          Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((y.1.val : ℤ) - z.1.val) := by omega
      have ht2 : Int.natAbs ((x.2.val : ℤ) - z.2.val) ≤
          Int.natAbs ((x.2.val : ℤ) - y.2.val) + Int.natAbs ((y.2.val : ℤ) - z.2.val) := by omega
      omega
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro d ⟨p, rfl⟩
  dsimp only
  exact_mod_cast hwalk p

/-- Manhattan distance is a lower bound on graph distance in `gridGraph3D m`. -/
theorem manhattan_le_edist_gridGraph3D (m : ℕ) (u v : Fin m × Fin m × Fin m) :
    ((Int.natAbs ((u.1.val : ℤ) - v.1.val) + Int.natAbs ((u.2.1.val : ℤ) - v.2.1.val) +
        Int.natAbs ((u.2.2.val : ℤ) - v.2.2.val) : ℕ) : ℕ∞) ≤
      (gridGraph3D m).edist u v := by
  have hwalk : ∀ {a b : Fin m × Fin m × Fin m} (p : (gridGraph3D m).Walk a b),
      Int.natAbs ((a.1.val : ℤ) - b.1.val) + Int.natAbs ((a.2.1.val : ℤ) - b.2.1.val) +
        Int.natAbs ((a.2.2.val : ℤ) - b.2.2.val) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hstep : Int.natAbs ((x.1.val : ℤ) - y.1.val) +
          Int.natAbs ((x.2.1.val : ℤ) - y.2.1.val) +
          Int.natAbs ((x.2.2.val : ℤ) - y.2.2.val) = 1 := by
        rcases (gridGraph3D_adj m x y).mp hxy with
          ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩
        · have h21 : x.2.1 = y.2.1 := congrArg Prod.fst h2
          have h22 : x.2.2 = y.2.2 := congrArg Prod.snd h2
          simp [h21, h22]; omega
        · have h21 : x.2.1 = y.2.1 := congrArg Prod.fst h2
          have h22 : x.2.2 = y.2.2 := congrArg Prod.snd h2
          simp [h21, h22]; omega
        · simp [h1, h3]; omega
        · simp [h1, h3]; omega
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega
      omega
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro d ⟨p, rfl⟩
  dsimp only
  exact_mod_cast hwalk p

private theorem manhattan_le_of_mem_graphBall_2D {m L : ℕ} {v w : Fin m × Fin m}
    (hw : w ∈ graphBall (gridGraph2D m) L {v}) :
    Int.natAbs ((v.1.val : ℤ) - w.1.val) + Int.natAbs ((v.2.val : ℤ) - w.2.val) ≤ L := by
  obtain ⟨a, ha, hdist⟩ := mem_graphBall_iff.mp hw
  have hav : a = v := Finset.mem_singleton.mp ha
  rcases hav with rfl
  exact_mod_cast (manhattan_le_edist_gridGraph2D m a w).trans hdist

private theorem manhattan_le_of_mem_graphBall_3D {m L : ℕ} {v w : Fin m × Fin m × Fin m}
    (hw : w ∈ graphBall (gridGraph3D m) L {v}) :
    Int.natAbs ((v.1.val : ℤ) - w.1.val) + Int.natAbs ((v.2.1.val : ℤ) - w.2.1.val) +
      Int.natAbs ((v.2.2.val : ℤ) - w.2.2.val) ≤ L := by
  obtain ⟨a, ha, hdist⟩ := mem_graphBall_iff.mp hw
  have hav : a = v := Finset.mem_singleton.mp ha
  rcases hav with rfl
  exact_mod_cast (manhattan_le_edist_gridGraph3D m a w).trans hdist

private theorem card_fin_near_le (m L : ℕ) (c : Fin m) :
    (Finset.univ.filter fun x : Fin m ↦ Int.natAbs ((c.val : ℤ) - x.val) ≤ L).card ≤
      2 * L + 1 := by
  let f : Fin m → ℕ := fun x ↦ x.val + L - c.val
  have hinj : Set.InjOn f
      ((Finset.univ.filter fun x : Fin m ↦ Int.natAbs ((c.val : ℤ) - x.val) ≤ L) :
        Set (Fin m)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    simp only [f] at hab
    exact Fin.ext (by omega)
  have himg : (Finset.univ.filter fun x : Fin m ↦ Int.natAbs ((c.val : ℤ) - x.val) ≤ L).image f ⊆
      Finset.range (2 * L + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_range, f]
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans_eq (Finset.card_range _)

/-- **2D lightcone volume bound (`main.tex:136`)**: the `L`-lightcone around any qubit on
`gridGraph2D m` contains at most `(2 L + 1)² = O(L²)` qubits. -/
theorem card_graphBall_gridGraph2D_le (m L : ℕ) (v : Fin m × Fin m) :
    (graphBall (gridGraph2D m) L {v}).card ≤ (2 * L + 1) ^ 2 := by
  classical
  let s1 := Finset.univ.filter fun x : Fin m ↦ Int.natAbs ((v.1.val : ℤ) - x.val) ≤ L
  let s2 := Finset.univ.filter fun y : Fin m ↦ Int.natAbs ((v.2.val : ℤ) - y.val) ≤ L
  have hsub : graphBall (gridGraph2D m) L {v} ⊆ s1 ×ˢ s2 := by
    intro w hw
    have hnat := manhattan_le_of_mem_graphBall_2D hw
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  calc
    (graphBall (gridGraph2D m) L {v}).card ≤ (s1 ×ˢ s2).card := Finset.card_le_card hsub
    _ = s1.card * s2.card := Finset.card_product s1 s2
    _ ≤ (2 * L + 1) * (2 * L + 1) := Nat.mul_le_mul (card_fin_near_le m L v.1)
        (card_fin_near_le m L v.2)
    _ = (2 * L + 1) ^ 2 := (sq _).symm

/-- **3D lightcone volume bound (`main.tex:138`)**: the `L`-lightcone around any qubit on
`gridGraph3D m` contains at most `(2 L + 1)³ = O(L³)` qubits. -/
theorem card_graphBall_gridGraph3D_le (m L : ℕ) (v : Fin m × Fin m × Fin m) :
    (graphBall (gridGraph3D m) L {v}).card ≤ (2 * L + 1) ^ 3 := by
  classical
  let s1 := Finset.univ.filter fun x : Fin m ↦ Int.natAbs ((v.1.val : ℤ) - x.val) ≤ L
  let s2 := Finset.univ.filter fun y : Fin m ↦ Int.natAbs ((v.2.1.val : ℤ) - y.val) ≤ L
  let s3 := Finset.univ.filter fun z : Fin m ↦ Int.natAbs ((v.2.2.val : ℤ) - z.val) ≤ L
  have hsub : graphBall (gridGraph3D m) L {v} ⊆ s1 ×ˢ (s2 ×ˢ s3) := by
    intro w hw
    have hnat := manhattan_le_of_mem_graphBall_3D hw
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
  calc
    (graphBall (gridGraph3D m) L {v}).card ≤ (s1 ×ˢ (s2 ×ˢ s3)).card := Finset.card_le_card hsub
    _ = s1.card * (s2.card * s3.card) := by rw [Finset.card_product, Finset.card_product]
    _ ≤ (2 * L + 1) * ((2 * L + 1) * (2 * L + 1)) :=
      Nat.mul_le_mul (card_fin_near_le m L v.1)
        (Nat.mul_le_mul (card_fin_near_le m L v.2.1) (card_fin_near_le m L v.2.2))
    _ = (2 * L + 1) ^ 3 := by ring

/-! ### Partition Fibers and Tensor-Product Strip States -/

section TensorStripStates

variable {V ι : Type*} [Fintype V] [DecidableEq ι]

/-- Fiber of a partition assignment `part : V → ι` over strip index `i`. -/
def partFiber (part : V → ι) (i : ι) : Finset V :=
  Finset.univ.filter fun v ↦ part v = i

theorem mem_partFiber_iff {part : V → ι} {i : ι} {v : V} :
    v ∈ partFiber part i ↔ part v = i := by
  simp [partFiber]

theorem disjoint_partFiber (part : V → ι) {i j : ι} (hij : i ≠ j) :
    Disjoint (partFiber part i) (partFiber part j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_partFiber_iff] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- Equivalence decomposing a global bitstring `x : V → Bool` into per-strip bitstrings. -/
def partitionBitsEquiv (part : V → ι) :
    (V → Bool) ≃ ∀ i : ι, partFiber part i → Bool where
  toFun x i v := x v.1
  invFun f v := f (part v) ⟨v, mem_partFiber_iff.mpr rfl⟩
  left_inv x := by ext v; rfl
  right_inv f := by
    ext i ⟨v, hv⟩
    have hpi : part v = i := mem_partFiber_iff.mp hv
    subst hpi
    rfl

variable [Fintype ι]

/-- Tensor product `⨂_{i : ι} |ψ_i⟩` of local strip states `ψ_i : QubitSpace (partFiber part i)`. -/
noncomputable def tensorStripState (part : V → ι)
    (ψ : ∀ i : ι, QubitSpace (partFiber part i)) : QubitSpace V :=
  WithLp.toLp 2 fun x : V → Bool ↦ ∏ i : ι, (ψ i).ofLp (restrictBits (partFiber part i) x)

@[simp]
theorem tensorStripState_ofLp (part : V → ι)
    (ψ : ∀ i : ι, QubitSpace (partFiber part i)) (x : V → Bool) :
    (tensorStripState part ψ).ofLp x = ∏ i : ι, (ψ i).ofLp (restrictBits (partFiber part i) x) := by
  unfold tensorStripState; rfl

/-- The computational basis state `|0^n⟩` equals the tensor product of strip `|0⟩` states. -/
theorem zeroState_eq_tensorStripState (part : V → ι) :
    zeroState V = tensorStripState part (fun i ↦ zeroState (partFiber part i)) := by
  ext x
  simp only [zeroState_ofLp, tensorStripState_ofLp]
  by_cases hx : x = fun _ ↦ false
  · subst hx
    rw [ite_eq_left rfl]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [ite_eq_left]
    ext v; exact restrictBits_apply _ _ v
  · rw [ite_eq_right hx]
    have hex : ∃ v : V, x v ≠ false := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨v, hv⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (part v)) ?_
    rw [ite_eq_right]
    intro heq
    have h1 := congrFun heq ⟨v, mem_partFiber_iff.mpr rfl⟩
    rw [restrictBits_apply] at h1
    exact hv h1

variable [DecidableEq V]

/-- The squared norm of a tensor product of strip states equals the product of squared norms. -/
theorem norm_sq_tensorStripState (part : V → ι)
    (ψ : ∀ i : ι, QubitSpace (partFiber part i)) :
    ‖tensorStripState part ψ‖ ^ 2 = ∏ i : ι, ‖ψ i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (partitionBitsEquiv part).symm.sum_comp]
  have hterm (f : ∀ i : ι, partFiber part i → Bool) :
      ‖(tensorStripState part ψ).ofLp ((partitionBitsEquiv part).symm f)‖ ^ 2 =
        ∏ i : ι, ‖(ψ i).ofLp (f i)‖ ^ 2 := by
    rw [tensorStripState_ofLp, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hr : restrictBits (partFiber part i) ((partitionBitsEquiv part).symm f) = f i := by
      ext ⟨v, hv⟩
      have hpi : part v = i := mem_partFiber_iff.mp hv
      simp only [restrictBits_apply, partitionBitsEquiv, Equiv.coe_fn_symm_mk]
      subst hpi
      rfl
    rw [hr]
  simp_rw [hterm, EuclideanSpace.norm_sq_eq]
  exact (Fintype.prod_sum fun i (b : partFiber part i → Bool) ↦ ‖(ψ i).ofLp b‖ ^ 2).symm

/-- Applying a single strip operator `embedOp (partFiber part i) A` to a tensor strip state acts
strictly on strip `i`. -/
theorem embedOp_apply_tensorStripState (part : V → ι)
    (ψ : ∀ j : ι, QubitSpace (partFiber part j)) (i : ι) (A : QubitOp (partFiber part i)) :
    embedOp (partFiber part i) A (tensorStripState part ψ) =
      tensorStripState part (Function.update ψ i (A (ψ i))) := by
  ext x
  set S := partFiber part i
  let b : S → Bool := restrictBits S x
  let r : {v : V // v ∉ S} → Bool := exteriorBits S x
  have hx : x = (splitBitsEquiv S).symm (b, r) := by
    ext v
    by_cases hv : v ∈ S
    · rw [splitBitsEquiv_symm_apply_of_mem S b r hv]; exact (restrictBits_apply S x ⟨v, hv⟩).symm
    · rw [splitBitsEquiv_symm_apply_of_notMem S b r hv]
      exact (exteriorBits_apply S x ⟨v, hv⟩).symm
  rw [hx, embedOp_apply_ofLp]
  let c : ℂ := ∏ j ∈ Finset.univ.erase i, (ψ j).ofLp (restrictBits (partFiber part j) x)
  have hslice : (WithLp.toLp 2 fun b' : S → Bool ↦
      (tensorStripState part ψ).ofLp ((splitBitsEquiv S).symm (b', r))) = c • ψ i := by
    ext b'
    simp only [tensorStripState_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hres : restrictBits (partFiber part j) ((splitBitsEquiv S).symm (b', r)) =
          restrictBits (partFiber part j) x := by
        ext ⟨v, hv⟩
        have hvS : v ∉ S := fun hvS ↦
          hji ((mem_partFiber_iff.mp hv).symm.trans (mem_partFiber_iff.mp hvS))
        rw [restrictBits_apply, restrictBits_apply, splitBitsEquiv_symm_apply_of_notMem S b' r hvS]
        exact exteriorBits_apply S x ⟨v, hvS⟩
      rw [hres]
    · rw [restrictBits_splitBitsEquiv_symm]
  rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorStripState_ofLp]
  rw [mul_comm c, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  dsimp only [c, b]
  congr 1
  · rw [Function.update_self, ← hx]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji, ← hx]

/-- Applying a product of disjoint strip operators to `|0^n⟩` produces the tensor product of
strip states `⨂_i M_i |0^{S_i}⟩`. -/
theorem prod_embedOp_apply_zeroState (part : V → ι)
    (M : ∀ i : ι, QubitOp (partFiber part i)) (l : List ι) (hl : l.Nodup) (hmem : ∀ i : ι, i ∈ l) :
    ((l.map fun i ↦ embedOp (partFiber part i) (M i)).prod) (zeroState V) =
      tensorStripState part (fun i ↦ M i (zeroState (partFiber part i))) := by
  have hgen : ∀ (xs : List ι), xs.Nodup →
      ((xs.map fun i ↦ embedOp (partFiber part i) (M i)).prod) (zeroState V) =
        tensorStripState part (fun i ↦
          if i ∈ xs then M i (zeroState (partFiber part i)) else zeroState (partFiber part i)) := by
    intro xs hxs
    induction xs with
    | nil =>
      simpa using zeroState_eq_tensorStripState part
    | cons i is ih =>
      have hnd := List.nodup_cons.mp hxs
      simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ih hnd.2, embedOp_apply_tensorStripState]
      congr 1
      ext j
      by_cases hji : j = i
      · subst hji; simp [hnd.1]
      · simp [hji]
  rw [hgen l hl]
  congr 1
  ext i
  simp [hmem i]

end TensorStripStates

/-! ### 2D and 3D Overlapping `4L`-Wide Strip Partitions (Algorithm 1, `main.tex:116-118`) -/

/-- Strip index for the first strip partition `{Aᵢ}`: strip `k` covers rows `[(4k-1)L, (4k+3)L)`
(clipped at `0` for `k = 0`), of width at most `4L`. -/
def stripAIndex (L r : ℕ) : ℕ := (r + L) / (4 * L)

/-- Strip index for the shifted strip partition `{Bⱼ}`: strip `0` covers `[0, L)` (empty central
region) and strip `k + 1` covers `[(4k+1)L, (4k+5)L)`, each of width at most `4L`. -/
def stripBIndex (L r : ℕ) : ℕ := (r + 3 * L) / (4 * L)

/-- Central region predicate for the `{Aᵢ⁰}` bands: rows `[4kL, (4k+2)L)`. -/
def isCentralA (L r : ℕ) : Prop := (r / (2 * L)) % 2 = 0

/-- Central region predicate for the `{Bⱼ⁰}` bands: rows `[(4k+2)L, (4k+4)L)`. -/
def isCentralB (L r : ℕ) : Prop := (r / (2 * L)) % 2 = 1

theorem isCentralA_iff (L r : ℕ) : isCentralA L r ↔ (r / (2 * L)) % 2 = 0 := by
  unfold isCentralA; rfl

theorem isCentralB_iff (L r : ℕ) : isCentralB L r ↔ (r / (2 * L)) % 2 = 1 := by
  unfold isCentralB; rfl

instance instDecidableIsCentralA (L r : ℕ) : Decidable (isCentralA L r) :=
  decidable_of_iff' _ (isCentralA_iff L r)

instance instDecidableIsCentralB (L r : ℕ) : Decidable (isCentralB L r) :=
  decidable_of_iff' _ (isCentralB_iff L r)

theorem not_isCentralA_iff_isCentralB (L r : ℕ) : ¬isCentralA L r ↔ isCentralB L r := by
  simp only [isCentralA, isCentralB]; omega

/-- Any row within distance `L` of a central `A`-row lies in the same `A`-strip. -/
theorem stripAIndex_eq_of_isCentralA {L r r' : ℕ} (hL : 1 ≤ L) (hc : isCentralA L r)
    (hdist : Int.natAbs ((r : ℤ) - (r' : ℤ)) ≤ L) :
    stripAIndex L r' = stripAIndex L r := by
  simp only [stripAIndex, isCentralA] at *
  set q := r / (2 * L)
  have h2L : 0 < 2 * L := by omega
  have h4L : 0 < 4 * L := by omega
  have hr_lo : q * (2 * L) ≤ r := Nat.div_mul_le_self r (2 * L)
  have hr_hi : r < (q + 1) * (2 * L) := by
    have hlt := Nat.lt_div_mul_add (a := r) h2L
    change r < q * (2 * L) + 2 * L at hlt
    linarith
  set k := q / 2
  have hq : q = 2 * k := by omega
  have hr_lo' : 4 * k * L ≤ r := by nlinarith
  have hr_hi' : r < (4 * k + 2) * L := by nlinarith
  have hr'_lo : r ≤ r' + L := by omega
  have hr'_hi : r' ≤ r + L := by omega
  have h1 : (r + L) / (4 * L) = k := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  have h2 : (r' + L) / (4 * L) = k := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  exact h2.trans h1.symm

/-- Any row within distance `L` of a central `B`-row lies in the same `B`-strip. -/
theorem stripBIndex_eq_of_isCentralB {L r r' : ℕ} (hL : 1 ≤ L) (hc : isCentralB L r)
    (hdist : Int.natAbs ((r : ℤ) - (r' : ℤ)) ≤ L) :
    stripBIndex L r' = stripBIndex L r := by
  simp only [stripBIndex, isCentralB] at *
  set q := r / (2 * L)
  have h2L : 0 < 2 * L := by omega
  have hr_lo : q * (2 * L) ≤ r := Nat.div_mul_le_self r (2 * L)
  have hr_hi : r < (q + 1) * (2 * L) := by
    have hlt := Nat.lt_div_mul_add (a := r) h2L
    change r < q * (2 * L) + 2 * L at hlt
    linarith
  set k := q / 2
  have hq : q = 2 * k + 1 := by omega
  have hr_lo' : (4 * k + 2) * L ≤ r := by nlinarith
  have hr_hi' : r < (4 * k + 4) * L := by nlinarith
  have hr'_lo : r ≤ r' + L := by omega
  have hr'_hi : r' ≤ r + L := by omega
  have h1 : (r + 3 * L) / (4 * L) = k + 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  have h2 : (r' + 3 * L) / (4 * L) = k + 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  exact h2.trans h1.symm

/-- Bounded strip-index type `Fin (m + 1)` suffices for all rows `r < m` when `L ≥ 1`. -/
def stripAFin (m L : ℕ) (hL : 1 ≤ L) (r : Fin m) : Fin (m + 1) :=
  ⟨stripAIndex L r.val, by
    simp only [stripAIndex]
    have h4L : 0 < 4 * L := by omega
    have hsub : 4 * L - 1 + 1 = 4 * L := Nat.sub_add_cancel (by omega)
    have : (r.val + L) / (4 * L) ≤ r.val := by
      rw [Nat.div_le_iff_le_mul_add_pred h4L]; nlinarith
    omega⟩

/-- Bounded strip-index type `Fin (m + 1)` for the shifted `B`-strips when `L ≥ 1`. -/
def stripBFin (m L : ℕ) (hL : 1 ≤ L) (r : Fin m) : Fin (m + 1) :=
  ⟨stripBIndex L r.val, by
    simp only [stripBIndex]
    have h4L : 0 < 4 * L := by omega
    have hsub : 4 * L - 1 + 1 = 4 * L := Nat.sub_add_cancel (by omega)
    have : (r.val + 3 * L) / (4 * L) ≤ r.val + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred h4L]; nlinarith
    omega⟩

/-- Lightcone containment for central `A`-sites on the 2D `m × m` lattice (`main.tex:116-117`). -/
theorem graphBall_subset_stripA_2D {m L : ℕ} (hL : 1 ≤ L) {v : Fin m × Fin m}
    (hc : isCentralA L v.1.val) :
    graphBall (gridGraph2D m) L {v} ⊆
      partFiber (fun w : Fin m × Fin m ↦ stripAFin m L hL w.1) (stripAFin m L hL v.1) := by
  intro w hw
  have hnat := manhattan_le_of_mem_graphBall_2D hw
  rw [mem_partFiber_iff]
  exact Fin.ext (stripAIndex_eq_of_isCentralA hL hc (by omega))

/-- Lightcone containment for central `B`-sites on the 2D `m × m` lattice (`main.tex:116-117`). -/
theorem graphBall_subset_stripB_2D {m L : ℕ} (hL : 1 ≤ L) {v : Fin m × Fin m}
    (hc : isCentralB L v.1.val) :
    graphBall (gridGraph2D m) L {v} ⊆
      partFiber (fun w : Fin m × Fin m ↦ stripBFin m L hL w.1) (stripBFin m L hL v.1) := by
  intro w hw
  have hnat := manhattan_le_of_mem_graphBall_2D hw
  rw [mem_partFiber_iff]
  exact Fin.ext (stripBIndex_eq_of_isCentralB hL hc (by omega))

/-- Lightcone containment for central `A`-sites on the 3D `m × m × m` cubic lattice. -/
theorem graphBall_subset_stripA_3D {m L : ℕ} (hL : 1 ≤ L) {v : Fin m × Fin m × Fin m}
    (hc : isCentralA L v.1.val) :
    graphBall (gridGraph3D m) L {v} ⊆
      partFiber (fun w : Fin m × Fin m × Fin m ↦ stripAFin m L hL w.1) (stripAFin m L hL v.1) := by
  intro w hw
  have hnat := manhattan_le_of_mem_graphBall_3D hw
  rw [mem_partFiber_iff]
  exact Fin.ext (stripAIndex_eq_of_isCentralA hL hc (by omega))

/-- Lightcone containment for central `B`-sites on the 3D `m × m × m` cubic lattice. -/
theorem graphBall_subset_stripB_3D {m L : ℕ} (hL : 1 ≤ L) {v : Fin m × Fin m × Fin m}
    (hc : isCentralB L v.1.val) :
    graphBall (gridGraph3D m) L {v} ⊆
      partFiber (fun w : Fin m × Fin m × Fin m ↦ stripBFin m L hL w.1) (stripBFin m L hL v.1) := by
  intro w hw
  have hnat := manhattan_le_of_mem_graphBall_3D hw
  rw [mem_partFiber_iff]
  exact Fin.ext (stripBIndex_eq_of_isCentralB hL hc (by omega))

/-! ### Intrinsic Local Trotterized Operators and Strip Factorization Identity -/

section StripFactorization

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Local Trotterized Heisenberg operator `W_v†(T, N) O_v W_v(T, N)` on the full Hilbert space. -/
noncomputable def localTrotterHeisenberg (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) : QubitOp V :=
  star (trotterUnitary ℏ (H.localTotal {v} L) T N) * embedSingle v (O v) *
    trotterUnitary ℏ (H.localTotal {v} L) T N

/-- Unfolding formula for `localTrotterHeisenberg`. -/
theorem localTrotterHeisenberg_eq (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) :
    localTrotterHeisenberg H ℏ O T L N v =
      star (trotterUnitary ℏ (H.localTotal {v} L) T N) * embedSingle v (O v) *
        trotterUnitary ℏ (H.localTotal {v} L) T N := by
  unfold localTrotterHeisenberg; rfl

/-- Intrinsic local Trotterized Heisenberg operator computed strictly inside the
`2^{|B_L(v)|}`-dimensional Hilbert space `QubitSpace (graphBall G L {v})`. -/
noncomputable def localTrotterHeisenbergIntrinsic (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) : QubitOp (graphBall G L {v}) :=
  let vBall : graphBall G L {v} := ⟨v, subset_graphBall G L {v} (Finset.mem_singleton_self v)⟩
  let Wloc : QubitOp (graphBall G L {v}) := trotterUnitary ℏ (H.localIntrinsic {v} L) T N
  star Wloc * embedSingle vBall (O v) * Wloc

/-- Embedding `localTrotterHeisenbergIntrinsic` yields `localTrotterHeisenberg`. -/
theorem embedOp_localTrotterHeisenbergIntrinsic (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) :
    embedOp (graphBall G L {v}) (localTrotterHeisenbergIntrinsic H ℏ O T L N v) =
      localTrotterHeisenberg H ℏ O T L N v := by
  simp only [localTrotterHeisenbergIntrinsic, localTrotterHeisenberg, map_mul, map_star,
    embedOp_embedSingle, embedOp_trotterUnitary]
  have hH : (fun s ↦ embedOp (graphBall G L {v}) (H.localIntrinsic {v} L s)) =
      H.localTotal {v} L := by
    funext s; exact H.embedOp_localIntrinsic {v} L s
  rw [hH]

/-- Norm of `localTrotterHeisenberg` is bounded by `‖O v‖`. -/
theorem norm_localTrotterHeisenberg_le (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) :
    ‖localTrotterHeisenberg H ℏ O T L N v‖ = ‖O v‖ := by
  have hW := trotterUnitary_mem_unitary ℏ (H.isSelfAdjoint_localTotal {v} L) T N
  simp only [localTrotterHeisenberg]
  rw [CStarRing.norm_mul_mem_unitary _ hW,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW), norm_embedSingle]

/-- Norm of `localTrotterHeisenbergIntrinsic` equals `‖O v‖`. -/
theorem norm_localTrotterHeisenbergIntrinsic (H : LocalHamiltonian G) (ℏ : ℝ)
    (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ) (v : V) :
    ‖localTrotterHeisenbergIntrinsic H ℏ O T L N v‖ = ‖O v‖ := by
  rw [← norm_embedOp, embedOp_localTrotterHeisenbergIntrinsic, norm_localTrotterHeisenberg_le]

/-- Ordered list of sites in `s : Finset V` (chosen deterministically via `Finset.toList`). -/
noncomputable def siteList (s : Finset V) : List V := s.toList

/-- Intrinsic strip operator multiplying the local Trotterized Heisenberg operators of sites
`v ∈ central ∩ partFiber part i`, computed strictly inside `QubitOp (partFiber part i)`. -/
noncomputable def stripOperator {ι : Type*} [DecidableEq ι]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ)
    (part : V → ι) (central : Finset V)
    (hball : ∀ v ∈ central, graphBall G L {v} ⊆ partFiber part (part v)) (i : ι) :
    QubitOp (partFiber part i) :=
  let sites := (central ∩ partFiber part i).attach
  (sites.toList.map fun v ↦
    embedSub (by
      have hv1 : v.1 ∈ central := (Finset.mem_inter.mp v.2).1
      have hv2 : part v.1 = i := mem_partFiber_iff.mp (Finset.mem_inter.mp v.2).2
      simpa [hv2] using hball v.1 hv1)
      (localTrotterHeisenbergIntrinsic H ℏ O T L N v.1)).prod

/-- Norm of `stripOperator` is at most `1` whenever `∀ v, ‖O v‖ ≤ 1`. -/
theorem norm_stripOperator_le_one {ι : Type*} [DecidableEq ι]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1)
    (T : ℝ) (L N : ℕ) (part : V → ι) (central : Finset V)
    (hball : ∀ v ∈ central, graphBall G L {v} ⊆ partFiber part (part v)) (i : ι) :
    ‖stripOperator H ℏ O T L N part central hball i‖ ≤ 1 := by
  simp only [stripOperator]
  set l := (central ∩ partFiber part i).attach.toList
  have hfactor : ∀ v ∈ l,
      ‖embedSub (by
        have hv1 : v.1 ∈ central := (Finset.mem_inter.mp v.2).1
        have hv2 : part v.1 = i := mem_partFiber_iff.mp (Finset.mem_inter.mp v.2).2
        simpa [hv2] using hball v.1 hv1)
        (localTrotterHeisenbergIntrinsic H ℏ O T L N v.1)‖ ≤ 1 := by
    intro v _
    rw [← norm_embedOp, embedOp_embedSub, embedOp_localTrotterHeisenbergIntrinsic,
      norm_localTrotterHeisenberg_le]
    exact hO v.1
  clear_value l
  induction l with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      ‖_ * _‖ ≤ ‖_‖ * ‖_‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hfactor v (by simp))
          (ih fun w hw ↦ hfactor w (List.mem_cons_of_mem _ hw)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Embedding `stripOperator` equals the ordered product of `localTrotterHeisenberg` over the
central sites in strip `i`. -/
theorem embedOp_stripOperator {ι : Type*} [DecidableEq ι]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ)
    (part : V → ι) (central : Finset V)
    (hball : ∀ v ∈ central, graphBall G L {v} ⊆ partFiber part (part v)) (i : ι) :
    embedOp (partFiber part i) (stripOperator H ℏ O T L N part central hball i) =
      (((central ∩ partFiber part i).attach.toList.map Subtype.val).map
        (localTrotterHeisenberg H ℏ O T L N)).prod := by
  simp only [stripOperator, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  simp only [Function.comp_apply, embedOp_embedSub, embedOp_localTrotterHeisenbergIntrinsic]

/-- The local strip state `|Ψ_{A_i}⟩ = M_{A_i} |0^{A_i}⟩` computed on strip `i` (Algorithm 1,
`main.tex:128`). -/
noncomputable def stripStateA {ιA : Type*} [DecidableEq ιA]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ)
    (partA : V → ιA) (A0 : Finset V)
    (hA : ∀ v ∈ A0, graphBall G L {v} ⊆ partFiber partA (partA v)) (i : ιA) :
    QubitSpace (partFiber partA i) :=
  stripOperator H ℏ O T L N partA A0 hA i (zeroState (partFiber partA i))

/-- The local strip state `|Ψ_{B_j}⟩ = M_{B_j}† |0^{B_j}⟩` computed on strip `j` (Algorithm 1,
`main.tex:130-131`). -/
noncomputable def stripStateB {ιB : Type*} [DecidableEq ιB]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ)
    (partB : V → ιB) (B0 : Finset V)
    (hB : ∀ v ∈ B0, graphBall G L {v} ⊆ partFiber partB (partB v)) (j : ιB) :
    QubitSpace (partFiber partB j) :=
  star (stripOperator H ℏ O T L N partB B0 hB j) (zeroState (partFiber partB j))

/-- Canonical flattened site ordering induced by a strip partition `(part, central)`. -/
noncomputable def partitionSiteOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (part : V → ι) (central : Finset V) : List V :=
  (Finset.univ : Finset ι).toList.flatMap fun i ↦
    (central ∩ partFiber part i).attach.toList.map Subtype.val

private theorem list_prod_flatMap {α β M : Type*} [Monoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).prod = (l.map fun a ↦ ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

private theorem partitionSiteOrder_nodup_and_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (part : V → ι) (central : Finset V) :
    (partitionSiteOrder part central).Nodup ∧
      ∀ v : V, v ∈ partitionSiteOrder part central ↔ v ∈ central := by
  unfold partitionSiteOrder
  constructor
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · exact ((central ∩ partFiber part i).attach.nodup_toList).map Subtype.val_injective
    · refine (Finset.nodup_toList (Finset.univ : Finset ι)).imp_of_mem
        fun {i j} _ _ hij v hvi hvj ↦ ?_
      obtain ⟨⟨v1, hv1⟩, _, rfl⟩ := List.mem_map.mp hvi
      obtain ⟨⟨v2, hv2⟩, _, heq⟩ := List.mem_map.mp hvj
      have h1 : part v1 = i := mem_partFiber_iff.mp (Finset.mem_inter.mp hv1).2
      have h2 : part v2 = j := mem_partFiber_iff.mp (Finset.mem_inter.mp hv2).2
      exact hij (h1.symm.trans (congrArg part heq.symm |>.trans h2))
  · intro v
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_inter, mem_partFiber_iff]
    constructor
    · rintro ⟨_, x, ⟨hx, _⟩, rfl⟩; exact hx
    · intro hv; exact ⟨part v, v, ⟨hv, rfl⟩, rfl⟩

/-- **Exact Strip Factorization Identity (Algorithm 1, `main.tex:131`)**:
The inner product `⟨⨂_j Ψ_{B_j} | ⨂_i Ψ_{A_i}⟩` of the independently computed tensor-product
strip states equals the exact expectation value of the ordered product of all local Trotterized
Heisenberg operators over `B⁰` followed by `A⁰`. -/
theorem strip_factorization_identity {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) (L N : ℕ)
    (partA : V → ιA) (partB : V → ιB) (A0 : Finset V)
    (hA : ∀ v ∈ A0, graphBall G L {v} ⊆ partFiber partA (partA v))
    (hB : ∀ v ∈ A0ᶜ, graphBall G L {v} ⊆ partFiber partB (partB v)) :
    let ΨA := tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)
    let ΨB := tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB)
    let ord := partitionSiteOrder partB A0ᶜ ++ partitionSiteOrder partA A0
    ord.Nodup ∧ (∀ v : V, v ∈ ord) ∧
    ⟪ΨB, ΨA⟫_ℂ =
      expectationValue (zeroState V) (ord.map (localTrotterHeisenberg H ℏ O T L N)).prod := by
  intro ΨA ΨB ord
  have hordA := partitionSiteOrder_nodup_and_mem partA A0
  have hordB := partitionSiteOrder_nodup_and_mem partB A0ᶜ
  have hdisj : List.Disjoint (partitionSiteOrder partB A0ᶜ) (partitionSiteOrder partA A0) := by
    intro v hvB hvA
    have h1 := (hordB.2 v).mp hvB
    have h2 := (hordA.2 v).mp hvA
    exact (Finset.mem_compl.mp h1) h2
  have hnodup : ord.Nodup :=
    List.nodup_append.mpr ⟨hordB.1, hordA.1, fun a ha b hb hab ↦ hdisj (hab ▸ ha) hb⟩
  have hmem : ∀ v : V, v ∈ ord := fun v ↦ by
    rw [List.mem_append, hordB.2, hordA.2, Finset.mem_compl]
    exact em' (v ∈ A0)
  refine ⟨hnodup, hmem, ?_⟩
  have hprod_A :
      ((partitionSiteOrder partA A0).map (localTrotterHeisenberg H ℏ O T L N)).prod =
        ((Finset.univ : Finset ιA).toList.map fun i ↦
          embedOp (partFiber partA i) (stripOperator H ℏ O T L N partA A0 hA i)).prod := by
    rw [partitionSiteOrder, list_prod_flatMap]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    exact (embedOp_stripOperator H ℏ O T L N partA A0 hA i).symm
  have hprod_B :
      ((partitionSiteOrder partB A0ᶜ).map (localTrotterHeisenberg H ℏ O T L N)).prod =
        ((Finset.univ : Finset ιB).toList.map fun j ↦
          embedOp (partFiber partB j) (stripOperator H ℏ O T L N partB A0ᶜ hB j)).prod := by
    rw [partitionSiteOrder, list_prod_flatMap]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    exact (embedOp_stripOperator H ℏ O T L N partB A0ᶜ hB j).symm
  have hΨA_eq :
      ΨA = (((partitionSiteOrder partA A0).map (localTrotterHeisenberg H ℏ O T L N)).prod)
        (zeroState V) := by
    rw [hprod_A]
    exact (prod_embedOp_apply_zeroState partA (stripOperator H ℏ O T L N partA A0 hA)
      (Finset.univ : Finset ιA).toList (Finset.nodup_toList _)
      (fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i))).symm
  have hΨB_eq :
      ΨB = star (((partitionSiteOrder partB A0ᶜ).map (localTrotterHeisenberg H ℏ O T L N)).prod)
        (zeroState V) := by
    rw [hprod_B]
    have hstar_prod :
        star (((Finset.univ : Finset ιB).toList.map fun j ↦
          embedOp (partFiber partB j) (stripOperator H ℏ O T L N partB A0ᶜ hB j)).prod) =
          ((Finset.univ : Finset ιB).toList.map fun j ↦
            embedOp (partFiber partB j)
              (star (stripOperator H ℏ O T L N partB A0ᶜ hB j))).prod := by
      have hgen : ∀ (l : List ιB), l.Nodup →
          star ((l.map fun j ↦
              embedOp (partFiber partB j) (stripOperator H ℏ O T L N partB A0ᶜ hB j)).prod) =
            (l.map fun j ↦
              embedOp (partFiber partB j)
                (star (stripOperator H ℏ O T L N partB A0ᶜ hB j))).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons j js ih =>
          have hnd := List.nodup_cons.mp hl
          simp only [List.map_cons, List.prod_cons, star_mul, ih hnd.2, ← map_star]
          have hcomm : Commute
              (embedOp (partFiber partB j) (star (stripOperator H ℏ O T L N partB A0ᶜ hB j)))
              ((js.map fun k ↦ embedOp (partFiber partB k)
                (star (stripOperator H ℏ O T L N partB A0ᶜ hB k))).prod) :=
            Commute.list_prod_right _ _ fun x hx ↦ by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
              exact embedOp_commute_of_disjoint
                (disjoint_partFiber partB fun h ↦ hnd.1 (by rwa [h])) _ _
          exact hcomm.symm.eq
      exact hgen _ (Finset.nodup_toList _)
    rw [hstar_prod]
    exact (prod_embedOp_apply_zeroState partB
      (fun j ↦ star (stripOperator H ℏ O T L N partB A0ᶜ hB j))
      (Finset.univ : Finset ιB).toList (Finset.nodup_toList _)
      (fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j))).symm
  rw [hΨA_eq, hΨB_eq]
  simp only [expectationValue_eq_inner, ord, List.map_append, List.prod_append,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Norms of `ΨA` and `ΨB` are at most `1` whenever every `‖O v‖ ≤ 1`. -/
theorem norm_tensorStripState_A_le_one {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1)
    (T : ℝ) (L N : ℕ) (partA : V → ιA) (A0 : Finset V)
    (hA : ∀ v ∈ A0, graphBall G L {v} ⊆ partFiber partA (partA v)) :
    ‖tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_tensorStripState]
  refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
  rw [sq_le_one_iff₀ (norm_nonneg _)]
  calc
    ‖stripStateA H ℏ O T L N partA A0 hA i‖
      ≤ ‖stripOperator H ℏ O T L N partA A0 hA i‖ * ‖zeroState (partFiber partA i)‖ :=
        (stripOperator H ℏ O T L N partA A0 hA i).le_opNorm _
    _ ≤ 1 * 1 := by
      rw [norm_zeroState]
      exact mul_le_mul_of_nonneg_right (norm_stripOperator_le_one H ℏ O hO T L N partA A0 hA i)
        zero_le_one
    _ = 1 := one_mul 1

/-- Norm of `ΨB` is at most `1` whenever every `‖O v‖ ≤ 1`. -/
theorem norm_tensorStripState_B_le_one {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (H : LocalHamiltonian G) (ℏ : ℝ) (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1)
    (T : ℝ) (L N : ℕ) (partB : V → ιB) (B0 : Finset V)
    (hB : ∀ v ∈ B0, graphBall G L {v} ⊆ partFiber partB (partB v)) :
    ‖tensorStripState partB (stripStateB H ℏ O T L N partB B0 hB)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_tensorStripState]
  refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
  rw [sq_le_one_iff₀ (norm_nonneg _)]
  calc
    ‖stripStateB H ℏ O T L N partB B0 hB j‖
      ≤ ‖star (stripOperator H ℏ O T L N partB B0 hB j)‖ * ‖zeroState (partFiber partB j)‖ :=
        (star (stripOperator H ℏ O T L N partB B0 hB j)).le_opNorm _
    _ ≤ 1 * 1 := by
      rw [norm_star, norm_zeroState]
      exact mul_le_mul_of_nonneg_right (norm_stripOperator_le_one H ℏ O hO T L N partB B0 hB j)
        zero_le_one
    _ = 1 := one_mul 1

end StripFactorization

/-! ### BGM Strip-Overlap Importance Sampling (`ε^{SSC}`, `main.tex:101, 131, 138`) -/

section BGMSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized Born probability weight `|ψ(x)|² / ‖ψ‖²` of computational-basis bitstring `x`. -/
noncomputable def bornWeight (ψ : QubitSpace V) (x : V → Bool) : ℝ :=
  ‖ψ.ofLp x‖ ^ 2 / ‖ψ‖ ^ 2

theorem bornWeight_nonneg (ψ : QubitSpace V) (x : V → Bool) : 0 ≤ bornWeight ψ x := by
  unfold bornWeight; positivity

theorem sum_bornWeight {ψ : QubitSpace V} (hψ : ψ ≠ 0) :
    ∑ x : V → Bool, bornWeight ψ x = 1 := by
  simp only [bornWeight, ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))

/-- For a tensor product of nonzero strip states, the Born distribution factorizes as the
product of the independent strip measurement distributions (`Cslib.Quantum.measure`). -/
theorem bornWeight_tensorStripState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (part : V → ι) (ψ : ∀ i : ι, QubitSpace (partFiber part i)) (x : V → Bool) :
    bornWeight (tensorStripState part ψ) x =
      ∏ i : ι, bornWeight (ψ i) (restrictBits (partFiber part i) x) := by
  simp only [bornWeight, tensorStripState_ofLp, norm_prod, Finset.prod_pow,
    norm_sq_tensorStripState, Finset.prod_div_distrib]

/-- Single-sample Bravyi–Gosset–Movassagh importance-sampling estimator
`Z(x) = ‖ΨA‖² * conj(ΨB(x)) / conj(ΨA(x))` for estimating `⟨ΨB | ΨA⟩`. -/
noncomputable def bgmEstimator (ΨA ΨB : QubitSpace V) (x : V → Bool) : ℂ :=
  if ΨA.ofLp x = 0 then 0
  else ((‖ΨA‖ ^ 2 : ℝ) : ℂ) * star (ΨB.ofLp x) / star (ΨA.ofLp x)

private theorem complex_norm_sq_eq_star_mul (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem complex_norm_pow_two_eq_star_mul (z : ℂ) :
    (‖z‖ : ℂ) ^ 2 = star z * z := by
  rw [← Complex.ofReal_pow, complex_norm_sq_eq_star_mul]

/-- **Unbiasedness of the BGM estimator**: `E_{x ~ p_A}[Z(x)] = ⟨ΨB | ΨA⟩` whenever `ΨA ≠ 0`. -/
theorem bgmEstimator_expectation {ΨA ΨB : QubitSpace V} (hA : ΨA ≠ 0) :
    ∑ x : V → Bool, (bornWeight ΨA x : ℂ) * bgmEstimator ΨA ΨB x = ⟪ΨB, ΨA⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ΨA.ofLp x = 0
  · simp [bgmEstimator, hx]
  · simp only [bgmEstimator, ite_eq_right hx, bornWeight, Complex.ofReal_div, Complex.ofReal_pow]
    have hAn : (‖ΨA‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
    have hxstar : star (ΨA.ofLp x) ≠ 0 := star_ne_zero.mpr hx
    rw [RCLike.inner_apply, complex_norm_pow_two_eq_star_mul]
    simp only [Complex.star_def] at hxstar ⊢
    field_simp [hAn, hxstar]

/-- **Unit second-moment bound for the BGM estimator**:
`E_{x ~ p_A}[|Z(x)|²] ≤ ‖ΨA‖² ‖ΨB‖²`. -/
theorem bgmEstimator_second_moment_le {ΨA ΨB : QubitSpace V} (hA : ΨA ≠ 0) :
    ∑ x : V → Bool, bornWeight ΨA x * ‖bgmEstimator ΨA ΨB x‖ ^ 2 ≤ ‖ΨA‖ ^ 2 * ‖ΨB‖ ^ 2 := by
  have hterm : ∀ x : V → Bool,
      bornWeight ΨA x * ‖bgmEstimator ΨA ΨB x‖ ^ 2 ≤ ‖ΨA‖ ^ 2 * ‖ΨB.ofLp x‖ ^ 2 := by
    intro x
    by_cases hx : ΨA.ofLp x = 0
    · simp only [bgmEstimator, ite_eq_left hx, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    · simp only [bgmEstimator, ite_eq_right hx, bornWeight, norm_div, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ΨA‖), norm_star]
      have hAn : ‖ΨA‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
      have hxn : ‖ΨA.ofLp x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have heq : ‖ΨA.ofLp x‖ ^ 2 / ‖ΨA‖ ^ 2 * (‖ΨA‖ ^ 2 * ‖ΨB.ofLp x‖ / ‖ΨA.ofLp x‖) ^ 2 =
          ‖ΨA‖ ^ 2 * ‖ΨB.ofLp x‖ ^ 2 := by
        field_simp [hAn, hxn]
      exact le_of_eq heq
  calc
    ∑ x : V → Bool, bornWeight ΨA x * ‖bgmEstimator ΨA ΨB x‖ ^ 2
      ≤ ∑ x : V → Bool, ‖ΨA‖ ^ 2 * ‖ΨB.ofLp x‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ‖ΨA‖ ^ 2 * ∑ x : V → Bool, ‖ΨB.ofLp x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = ‖ΨA‖ ^ 2 * ‖ΨB‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq ΨB]

/-- Product Born probability weight for `S` independent samples `xs : Fin S → (V → Bool)`. -/
noncomputable def prodBornWeight (ΨA : QubitSpace V) {S : ℕ} (xs : Fin S → (V → Bool)) : ℝ :=
  ∏ s : Fin S, bornWeight ΨA (xs s)

theorem prodBornWeight_nonneg (ΨA : QubitSpace V) {S : ℕ} (xs : Fin S → (V → Bool)) :
    0 ≤ prodBornWeight ΨA xs :=
  Finset.prod_nonneg fun _ _ ↦ bornWeight_nonneg ΨA _

theorem sum_prodBornWeight {ΨA : QubitSpace V} (hA : ΨA ≠ 0) (S : ℕ) :
    ∑ xs : Fin S → (V → Bool), prodBornWeight ΨA xs = 1 := by
  simp only [prodBornWeight, ← Fintype.prod_sum, sum_bornWeight hA, Finset.prod_const_one]

/-- The `S`-sample BGM sample-mean estimator `μ̂_S = (1/S) ∑_{s=1}^S Z(x_s)`. -/
noncomputable def bgmSampleMean (ΨA ΨB : QubitSpace V) {S : ℕ} (xs : Fin S → (V → Bool)) : ℂ :=
  if ΨA = 0 then 0 else (1 / (S : ℂ)) * ∑ s : Fin S, bgmEstimator ΨA ΨB (xs s)

/-- When `ΨA = 0`, the BGM sample-mean estimator returns `0`. -/
theorem bgmSampleMean_of_eq_zero {ΨA ΨB : QubitSpace V} (hA : ΨA = 0) {S : ℕ}
    (xs : Fin S → (V → Bool)) :
    bgmSampleMean ΨA ΨB xs = 0 := by
  simp [bgmSampleMean, hA]

/-- **Chebyshev tail bound for the `S`-sample BGM estimator (`main.tex:101, 138`)**:
When `‖ΨA‖ ≤ 1`, `‖ΨB‖ ≤ 1`, `ΨA ≠ 0`, `S ≥ 1`, and `ε > 0`, the failure probability weight
of `{xs | ε < ‖bgmSampleMean ΨA ΨB xs - ⟨ΨB | ΨA⟩‖}` under `prodBornWeight ΨA` is at most
`1 / (S * ε²)`. -/
theorem bgmSampleMean_chebyshev {ΨA ΨB : QubitSpace V} (hA0 : ΨA ≠ 0)
    (hA1 : ‖ΨA‖ ≤ 1) (hB1 : ‖ΨB‖ ≤ 1) {S : ℕ} (hS : 1 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∑ xs ∈ Finset.univ.filter (fun xs : Fin S → (V → Bool) ↦
        ε < ‖bgmSampleMean ΨA ΨB xs - ⟪ΨB, ΨA⟫_ℂ‖), prodBornWeight ΨA xs ≤
      1 / ((S : ℝ) * ε ^ 2) := by
  classical
  set μ := ⟪ΨB, ΨA⟫_ℂ
  let Y : (V → Bool) → ℂ := fun x ↦ bgmEstimator ΨA ΨB x - μ
  have hY_mean : ∑ x : V → Bool, (bornWeight ΨA x : ℂ) * Y x = 0 := by
    simp only [Y, mul_sub, Finset.sum_sub_distrib, bgmEstimator_expectation hA0, ← Finset.sum_mul]
    have hsum1 : (∑ x : V → Bool, (bornWeight ΨA x : ℂ)) = 1 := by
      exact_mod_cast sum_bornWeight hA0
    rw [hsum1, one_mul, sub_self]
  have hY_var : ∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 ≤ 1 := by
    have hexpand (x : V → Bool) :
        (bornWeight ΨA x : ℂ) * (‖Y x‖ : ℂ) ^ 2 =
          (bornWeight ΨA x : ℂ) * (‖bgmEstimator ΨA ΨB x‖ : ℂ) ^ 2 -
          (bornWeight ΨA x : ℂ) * (star μ * bgmEstimator ΨA ΨB x) -
          (bornWeight ΨA x : ℂ) * (star (bgmEstimator ΨA ΨB x) * μ) +
          (bornWeight ΨA x : ℂ) * (‖μ‖ : ℂ) ^ 2 := by
      simp only [complex_norm_pow_two_eq_star_mul, Y, star_sub]
      ring
    have hsumC : ((∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x : V → Bool, bornWeight ΨA x * ‖bgmEstimator ΨA ΨB x‖ ^ 2 - ‖μ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ x : V → Bool, (bornWeight ΨA x : ℂ) * (star μ * bgmEstimator ΨA ΨB x) =
          star μ * μ := by
        have : ∀ x, (bornWeight ΨA x : ℂ) * (star μ * bgmEstimator ΨA ΨB x) =
            star μ * ((bornWeight ΨA x : ℂ) * bgmEstimator ΨA ΨB x) := fun _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, bgmEstimator_expectation hA0]
        rfl
      have h2 : ∑ x : V → Bool, (bornWeight ΨA x : ℂ) * (star (bgmEstimator ΨA ΨB x) * μ) =
          star μ * μ := by
        have hconj := congrArg star (bgmEstimator_expectation (ΨB := ΨB) hA0)
        simp only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal] at hconj
        have : ∀ x, (bornWeight ΨA x : ℂ) * (star (bgmEstimator ΨA ΨB x) * μ) =
            ((bornWeight ΨA x : ℂ) * star (bgmEstimator ΨA ΨB x)) * μ := fun _ ↦ by ring
        simp_rw [this, ← Finset.sum_mul]
        rw [show (∑ x : V → Bool, (bornWeight ΨA x : ℂ) * star (bgmEstimator ΨA ΨB x)) = star μ by
          simpa only [Complex.star_def] using hconj]
      have h3 : ∑ x : V → Bool, (bornWeight ΨA x : ℂ) * (‖μ‖ : ℂ) ^ 2 = (‖μ‖ : ℂ) ^ 2 := by
        rw [← Finset.sum_mul]
        have hsum1 : (∑ x : V → Bool, (bornWeight ΨA x : ℂ)) = 1 := by
          exact_mod_cast sum_bornWeight hA0
        rw [hsum1, one_mul]
      have hμsq : star μ * μ = (‖μ‖ : ℂ) ^ 2 := (complex_norm_pow_two_eq_star_mul μ).symm
      rw [h1, h2, h3, hμsq]
      ring
    have hEq : ∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 =
        (∑ x : V → Bool, bornWeight ΨA x * ‖bgmEstimator ΨA ΨB x‖ ^ 2) - ‖μ‖ ^ 2 :=
      Complex.ofReal_injective hsumC
    rw [hEq]
    have h2m := bgmEstimator_second_moment_le (ΨB := ΨB) hA0
    have hprod1 : ‖ΨA‖ ^ 2 * ‖ΨB‖ ^ 2 ≤ 1 := by
      have ha : ‖ΨA‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ΨA]
      have hb : ‖ΨB‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ΨB]
      nlinarith [sq_nonneg ‖ΨA‖, sq_nonneg ‖ΨB‖]
    linarith [sq_nonneg ‖μ‖]
  -- Compute exact expected squared error of `bgmSampleMean`.
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hSne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hSpos)
  have hmean_diff (xs : Fin S → (V → Bool)) :
      bgmSampleMean ΨA ΨB xs - μ = (1 / (S : ℂ)) * ∑ s : Fin S, Y (xs s) := by
    simp only [bgmSampleMean, ite_eq_right hA0, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hSne]
  have hExpSq_le :
      ∑ xs : Fin S → (V → Bool), prodBornWeight ΨA xs * ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 ≤
        1 / (S : ℝ) := by
    have hsq_C : ((∑ xs : Fin S → (V → Bool),
          prodBornWeight ΨA xs * ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 : ℝ) : ℂ) =
        (1 / ((S : ℂ) ^ 2)) * ∑ s : Fin S, ∑ t : Fin S,
          ∑ xs : Fin S → (V → Bool), (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs t)) := by
      push_cast
      have hterm (xs : Fin S → (V → Bool)) :
          (prodBornWeight ΨA xs : ℂ) * (‖bgmSampleMean ΨA ΨB xs - μ‖ : ℂ) ^ 2 =
            (1 / ((S : ℂ) ^ 2)) * ∑ s : Fin S, ∑ t : Fin S,
              (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs t)) := by
        calc
          (prodBornWeight ΨA xs : ℂ) * (‖bgmSampleMean ΨA ΨB xs - μ‖ : ℂ) ^ 2
            = (prodBornWeight ΨA xs : ℂ) *
                (((1 / (S : ℂ)) * ∑ s : Fin S, star (Y (xs s))) *
                  ((1 / (S : ℂ)) * ∑ t : Fin S, Y (xs t))) := by
              rw [hmean_diff xs, complex_norm_pow_two_eq_star_mul, star_mul, star_div₀, star_one,
                Complex.star_def, map_natCast, map_sum]
              simp only [← Complex.star_def]
              ring
          _ = (1 / ((S : ℂ) ^ 2)) *
                ((prodBornWeight ΨA xs : ℂ) *
                  ((∑ s : Fin S, star (Y (xs s))) * ∑ t : Fin S, Y (xs t))) := by ring
          _ = (1 / ((S : ℂ) ^ 2)) * ∑ s : Fin S, ∑ t : Fin S,
                (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs t)) := by
              congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    -- Evaluate each `(s, t)` inner sum (`0` for `s ≠ t`, variance for `s = t`).
    have hpair (s t : Fin S) :
        ∑ xs : Fin S → (V → Bool), (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs t)) =
          if s = t then ((∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 : ℝ) : ℂ) else 0 := by
      by_cases hst : s = t
      · subst hst
        rw [ite_eq_left rfl]
        let f : Fin S → (V → Bool) → ℂ := fun i x ↦
          if i = s then (bornWeight ΨA x : ℂ) * ((‖Y x‖ ^ 2 : ℝ) : ℂ) else (bornWeight ΨA x : ℂ)
        have hprod_eq (xs : Fin S → (V → Bool)) :
            (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs s)) =
              ∏ i : Fin S, f i (xs i) := by
          have hsq : star (Y (xs s)) * Y (xs s) = ((‖Y (xs s)‖ ^ 2 : ℝ) : ℂ) :=
            (complex_norm_sq_eq_star_mul (Y (xs s))).symm
          rw [hsq, prodBornWeight, Complex.ofReal_prod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (xs i)) (Finset.mem_univ s)]
          have hrest : ∏ i ∈ Finset.univ.erase s, f i (xs i) =
              ∏ i ∈ Finset.univ.erase s, (bornWeight ΨA (xs i) : ℂ) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [f, (Finset.mem_erase.mp hi).1]
          rw [hrest]
          simp only [f, ↓reduceIte]; ring
        simp_rw [hprod_eq]
        rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        have hones : ∏ i ∈ Finset.univ.erase s, ∑ x : V → Bool, f i x = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          simp only [f, ite_eq_right (Finset.mem_erase.mp hi).1]
          exact_mod_cast sum_bornWeight hA0
        rw [hones, mul_one]
        simp only [f, ↓reduceIte]
        push_cast; rfl
      · rw [ite_eq_right hst]
        let f : Fin S → (V → Bool) → ℂ := fun i x ↦
          if i = s then (bornWeight ΨA x : ℂ) * star (Y x)
          else if i = t then (bornWeight ΨA x : ℂ) * Y x
          else (bornWeight ΨA x : ℂ)
        have hprod_eq (xs : Fin S → (V → Bool)) :
            (prodBornWeight ΨA xs : ℂ) * (star (Y (xs s)) * Y (xs t)) =
              ∏ i : Fin S, f i (xs i) := by
          rw [prodBornWeight, Complex.ofReal_prod]
          have ht_mem : t ∈ Finset.univ.erase s :=
            Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ t⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
            ← Finset.mul_prod_erase (Finset.univ.erase s) _ ht_mem,
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (xs i)) (Finset.mem_univ s),
            ← Finset.mul_prod_erase (Finset.univ.erase s) (fun i ↦ f i (xs i)) ht_mem]
          have hrest : ∏ i ∈ (Finset.univ.erase s).erase t, f i (xs i) =
              ∏ i ∈ (Finset.univ.erase s).erase t, (bornWeight ΨA (xs i) : ℂ) :=
            Finset.prod_congr rfl fun i hi ↦ by
              have h1 : i ≠ t := (Finset.mem_erase.mp hi).1
              have h2 : i ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [f, h1, h2]
          rw [hrest]
          simp only [f, ↓reduceIte, ite_eq_right (Ne.symm hst)]
          ring
        simp_rw [hprod_eq]
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        simp only [f, ite_eq_right (Ne.symm hst), ↓reduceIte]
        exact hY_mean
    simp_rw [hpair] at hsq_C
    have hdiag : (∑ s : Fin S, ∑ t : Fin S,
        if s = t then ((∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 : ℝ) : ℂ) else 0) =
        (S : ℂ) * ((∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 : ℝ) : ℂ) := by
      simp [Finset.sum_ite_eq, Finset.mem_univ, nsmul_eq_mul]
    rw [hdiag] at hsq_C
    have hreal_eq :
        ∑ xs : Fin S → (V → Bool), prodBornWeight ΨA xs * ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 =
          (1 / (S : ℝ)) * ∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [hsq_C]
      push_cast
      field_simp [hSne]
    rw [hreal_eq]
    calc
      (1 / (S : ℝ)) * ∑ x : V → Bool, bornWeight ΨA x * ‖Y x‖ ^ 2
        ≤ (1 / (S : ℝ)) * 1 := mul_le_mul_of_nonneg_left hY_var (by positivity)
      _ = 1 / (S : ℝ) := mul_one _
  -- Markov's inequality on `{xs | ε < ‖bgmSampleMean - μ‖}`.
  set bad := Finset.univ.filter fun xs : Fin S → (V → Bool) ↦
    ε < ‖bgmSampleMean ΨA ΨB xs - μ‖
  have hmarkov : ε ^ 2 * ∑ xs ∈ bad, prodBornWeight ΨA xs ≤
      ∑ xs : Fin S → (V → Bool), prodBornWeight ΨA xs * ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun xs hxs ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
        fun xs _ _ ↦ mul_nonneg (prodBornWeight_nonneg ΨA xs) (sq_nonneg _))
    have hlt : ε < ‖bgmSampleMean ΨA ΨB xs - μ‖ := (Finset.mem_filter.mp hxs).2
    have hsq : ε ^ 2 ≤ ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hε) (le_of_lt hlt) 2
    calc
      ε ^ 2 * prodBornWeight ΨA xs = prodBornWeight ΨA xs * ε ^ 2 := mul_comm _ _
      _ ≤ prodBornWeight ΨA xs * ‖bgmSampleMean ΨA ΨB xs - μ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (prodBornWeight_nonneg ΨA xs)
  have hcomb : ε ^ 2 * ∑ xs ∈ bad, prodBornWeight ΨA xs ≤ 1 / (S : ℝ) := hmarkov.trans hExpSq_le
  rw [le_div_iff₀ (by positivity)]
  have hmul : (S : ℝ) * (ε ^ 2 * ∑ xs ∈ bad, prodBornWeight ΨA xs) ≤ (S : ℝ) * (1 / (S : ℝ)) :=
    mul_le_mul_of_nonneg_left hcomb (le_of_lt hSpos)
  rw [mul_one_div_cancel (ne_of_gt hSpos)] at hmul
  linarith

end BGMSampling


end Papers.arxiv_2301_11420
