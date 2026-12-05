module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Kim, SungSoon Kim, "Modified
   Ariki-Koike algebra and Yokounuma-Hecke like relations", arXiv:2308.10387,
   https://arxiv.org/abs/2308.10387, DOI: https://doi.org/10.1007/s10468-024-10286-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10387.Idempotents

/-!
# Symmetric Group Actions on $R[t_1, \ldots, t_n]$

This module formalizes Section 2.2 (`main.tex:914-985`) of Kim-Kim (`arXiv:2308.10387`):

- The $\mathfrak{S}(n)$-action (`symNPolyAction`) by $R$-algebra automorphisms on
  $R[t_1, \ldots, t_n]$ sending $t_i \mapsto t_{w(i)}$ and $b_k \mapsto b_{w \cdot k}$
  (`main.tex:916-922`).
- The $\mathfrak{S}(r)$-action (`symRPolyAction`) by $R$-algebra automorphisms on
  $R[t_1, \ldots, t_n]$ sending $b_k \mapsto b_{\sigma \circ k}$ (`\label{eq:sym_r action}`,
  `main.tex:924-934`), commuting with the $\mathfrak{S}(n)$-action (`main.tex:935`).
- Remark 2.6 (`\label{rem:OP}`, `main.tex:937-958`): ordered partitions
  `OrderedPartition r n`, the equivariant bijection `orderedPartitionEquiv`, and the
  $\mathfrak{S}(r)$-orbit characterization `sameSymROrbit_iff`.
- Lemma 2.7 (`\label{Ti_symm_pol}`, `main.tex:962-985`): if $a \in R[t_1, \ldots, t_n]$ satisfies
  $s_p \cdot a = a$, then $T_p a = a T_p$.

## Source correspondence

- `arXiv:2308.10387`, Section 2.2, Remark 2.6,
  Lemma 2.7, `main.tex:914-985`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial TauCeti TauCeti.BraidGroup

section SymmetricActions

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- Value permutation action of $\mathfrak{S}(r)$ on $[1, r]^n$:
$({}^\sigma k)_i = \sigma(k_i)$ (`main.tex:925`). -/
def valuePerm {r n : ℕ} (σ : Equiv.Perm (Fin r)) (k : Fin n → Fin r) : Fin n → Fin r :=
  fun i ↦ σ (k i)

@[simp]
theorem valuePerm_apply {r n : ℕ} (σ : Equiv.Perm (Fin r)) (k : Fin n → Fin r) (i : Fin n) :
    valuePerm σ k i = σ (k i) := by
  rfl

@[simp]
theorem valuePerm_one {r n : ℕ} (k : Fin n → Fin r) : valuePerm (1 : Equiv.Perm (Fin r)) k = k := by
  rfl

theorem valuePerm_mul {r n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin r)) (k : Fin n → Fin r) :
    valuePerm (σ₁ * σ₂) k = valuePerm σ₁ (valuePerm σ₂ k) := by
  rfl

/-- The $\mathfrak{S}(n)$ place-permutation action and $\mathfrak{S}(r)$ value-permutation action
on $[1, r]^n$ commute (`main.tex:935`, `main.tex:947`). -/
theorem placePerm_valuePerm_comm {r n : ℕ} (w : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin r))
    (k : Fin n → Fin r) :
    placePerm w (valuePerm σ k) = valuePerm σ (placePerm w k) := by
  funext i
  simp [placePerm_apply, valuePerm_apply]

private theorem sum_repr_bSub (x : ↥(polySubalgebra q u hΔ n)) :
    ∑ k : Fin n → Fin r, (idempotentBasis q u hΔ n).repr x k • bSub q u hΔ k = x := by
  have h := (idempotentBasis q u hΔ n).sum_repr x
  simpa only [coe_idempotentBasis_apply] using h

private theorem idempotentBasis_repr_sum_bSub (c : (Fin n → Fin r) → R) (k : Fin n → Fin r) :
    (idempotentBasis q u hΔ n).repr (∑ m : Fin n → Fin r, c m • bSub q u hΔ m) k = c k := by
  simp_rw [← coe_idempotentBasis_apply]
  change Finsupp.applyAddHom k
    ((idempotentBasis q u hΔ n).repr
      (∑ m : Fin n → Fin r, c m • idempotentBasis q u hΔ n m)) = c k
  simp only [map_sum, map_smul, Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Helper: any permutation $\pi$ of $[1, r]^n$ induces an $R$-algebra automorphism of
$R[t_1, \ldots, t_n]$ sending $b_k \mapsto b_{\pi(k)}$ (`main.tex:930-933`). -/
private noncomputable def permIdempotentAlgEquiv (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) (π : Equiv.Perm (Fin n → Fin r)) :
    ↥(polySubalgebra q u hΔ n) ≃ₐ[R] ↥(polySubalgebra q u hΔ n) := by
  let bBas := idempotentBasis q u hΔ n
  let linEquiv : ↥(polySubalgebra q u hΔ n) ≃ₗ[R] ↥(polySubalgebra q u hΔ n) :=
    bBas.equiv bBas π
  have hlin_b : ∀ k, linEquiv (bSub q u hΔ k) = bSub q u hΔ (π k) := by
    intro k
    rw [← coe_idempotentBasis_apply, ← coe_idempotentBasis_apply]
    exact bBas.equiv_apply (b' := bBas) (e := π) k
  refine AlgEquiv.ofLinearEquiv linEquiv ?_ ?_
  · rw [← sum_bSub (q := q) (u := u) (hΔ := hΔ) (n := n), map_sum]
    simp_rw [hlin_b]
    exact Equiv.sum_comp π (bSub q u hΔ)
  · intro x y
    have hx := (sum_repr_bSub x).symm
    have hy := (sum_repr_bSub y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, map_smul, smul_mul_assoc,
      mul_smul_comm, bSub_mul_bSub, hlin_b, hlin_b, bSub_mul_bSub]
    by_cases hkk' : k = k'
    · subst hkk'
      simp [hlin_b]
    · have hne : π k ≠ π k' := fun h ↦ hkk' (π.injective h)
      simp [hkk', hne]

private theorem permIdempotentAlgEquiv_bSub (π : Equiv.Perm (Fin n → Fin r))
    (k : Fin n → Fin r) :
    permIdempotentAlgEquiv q u hΔ n π (bSub q u hΔ k) = bSub q u hΔ (π k) := by
  have h := (idempotentBasis q u hΔ n).equiv_apply (b' := idempotentBasis q u hΔ n) (e := π) k
  simpa only [permIdempotentAlgEquiv, AlgEquiv.ofLinearEquiv_apply,
    coe_idempotentBasis_apply] using h

private def placePermEquiv (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin r) where
  toFun := placePerm w
  invFun := placePerm w⁻¹
  left_inv k := by funext i; simp
  right_inv k := by funext i; simp

private def valuePermEquiv (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n → Fin r) where
  toFun := valuePerm σ
  invFun := valuePerm σ⁻¹
  left_inv k := by funext i; simp
  right_inv k := by funext i; simp

/-- The $R$-algebra automorphism action of $\mathfrak{S}(n)$ on $R[t_1, \ldots, t_n]$
(`main.tex:916-922`), sending $w \cdot t_i = t_{w(i)}$ and $w \cdot b_k = b_{w \cdot k}$. -/
noncomputable def symNPolyAction (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) : Equiv.Perm (Fin n) →* (↥(polySubalgebra q u hΔ n) ≃ₐ[R] ↥(polySubalgebra q u hΔ n))
    where
  toFun w := permIdempotentAlgEquiv q u hΔ n (placePermEquiv w)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    conv_lhs => rw [← sum_repr_bSub x]
    conv_rhs => rw [← sum_repr_bSub x]
    simp [permIdempotentAlgEquiv_bSub, placePermEquiv]
  map_mul' w₁ w₂ := by
    apply AlgEquiv.ext
    intro x
    conv_lhs => rw [← sum_repr_bSub x]
    conv_rhs => rw [← sum_repr_bSub x]
    simp [permIdempotentAlgEquiv_bSub, placePermEquiv, placePerm_mul]

/-- Formula $w \cdot b_k = b_{w \cdot k}$ (`main.tex:921`). -/
@[simp]
theorem symNPolyAction_bSub (w : Equiv.Perm (Fin n)) (k : Fin n → Fin r) :
    symNPolyAction q u hΔ n w (bSub q u hΔ k) = bSub q u hΔ (placePerm w k) :=
  permIdempotentAlgEquiv_bSub (placePermEquiv w) k

/-- Compatibility with polynomial evaluation: $w \cdot f(t_1, \ldots, t_n) =
(\mathrm{rename}\ w\ f)(t_1, \ldots, t_n)$. -/
theorem symNPolyAction_polyEvalSubalgebraHom (w : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) R) :
    symNPolyAction q u hΔ n w (polyEvalSubalgebraHom q u hΔ n f) =
      polyEvalSubalgebraHom q u hΔ n (MvPolynomial.rename w f) := by
  rw [polyEvalSubalgebraHom_eq_sum_bSub, map_sum, polyEvalSubalgebraHom_eq_sum_bSub]
  simp_rw [map_smul, symNPolyAction_bSub]
  rw [← Equiv.sum_comp (placePermEquiv w) (fun k ↦ MvPolynomial.aeval (u ∘ k)
    (MvPolynomial.rename w f) • bSub q u hΔ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change MvPolynomial.aeval (u ∘ k) f • bSub q u hΔ (placePerm w k) =
    MvPolynomial.aeval (u ∘ placePerm w k) (MvPolynomial.rename w f) •
      bSub q u hΔ (placePerm w k)
  congr 1
  rw [MvPolynomial.aeval_rename]
  refine congrArg (fun g ↦ MvPolynomial.aeval g f) ?_
  funext i
  simp

/-- Formula $w \cdot t_i = t_{w(i)}$ (`main.tex:917`). -/
@[simp]
theorem symNPolyAction_t (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((symNPolyAction q u hΔ n w ⟨t q u hΔ i, t_mem_polySubalgebra i⟩ :
        ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      t q u hΔ (w i) := by
  have ht : (⟨t q u hΔ i, t_mem_polySubalgebra i⟩ : ↥(polySubalgebra q u hΔ n)) =
      polyEvalSubalgebraHom q u hΔ n (MvPolynomial.X i) := by
    ext; simp [coe_polyEvalSubalgebraHom]
  rw [ht, symNPolyAction_polyEvalSubalgebraHom, MvPolynomial.rename_X,
    coe_polyEvalSubalgebraHom, polyEvalHom_X]

/-- The $R$-algebra automorphism action of $\mathfrak{S}(r)$ on $R[t_1, \ldots, t_n]$
(`\label{eq:sym_r action}`, `main.tex:924-934`), sending ${}^\sigma b_k = b_{\sigma \circ k}$. -/
noncomputable def symRPolyAction (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) : Equiv.Perm (Fin r) →* (↥(polySubalgebra q u hΔ n) ≃ₐ[R] ↥(polySubalgebra q u hΔ n))
    where
  toFun σ := permIdempotentAlgEquiv q u hΔ n (valuePermEquiv σ)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    conv_lhs => rw [← sum_repr_bSub x]
    conv_rhs => rw [← sum_repr_bSub x]
    simp [permIdempotentAlgEquiv_bSub, valuePermEquiv]
  map_mul' σ₁ σ₂ := by
    apply AlgEquiv.ext
    intro x
    conv_lhs => rw [← sum_repr_bSub x]
    conv_rhs => rw [← sum_repr_bSub x]
    simp [permIdempotentAlgEquiv_bSub, valuePermEquiv, valuePerm_mul]

/-- Formula ${}^\sigma b_k = b_{\sigma \circ k}$ (`\label{eq:sym_r action}`, `main.tex:928`). -/
@[simp]
theorem symRPolyAction_bSub (σ : Equiv.Perm (Fin r)) (k : Fin n → Fin r) :
    symRPolyAction q u hΔ n σ (bSub q u hΔ k) = bSub q u hΔ (valuePerm σ k) :=
  permIdempotentAlgEquiv_bSub (valuePermEquiv σ) k

/-- Commutativity of the $\mathfrak{S}(n)$ and $\mathfrak{S}(r)$ actions on $R[t_1, \ldots, t_n]$
(`main.tex:935`, `main.tex:947`). -/
theorem symNPolyAction_symRPolyAction_comm (w : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin r))
    (a : ↥(polySubalgebra q u hΔ n)) :
    symNPolyAction q u hΔ n w (symRPolyAction q u hΔ n σ a) =
      symRPolyAction q u hΔ n σ (symNPolyAction q u hΔ n w a) := by
  conv_lhs => rw [← sum_repr_bSub a]
  conv_rhs => rw [← sum_repr_bSub a]
  simp [placePerm_valuePerm_comm]

/-- Ordered partitions $OP_r(n)$ of $[1, n]$ into $r$ pairwise disjoint (possibly empty) blocks. -/
structure OrderedPartition (r n : ℕ) where
  /-- The $r$-tuple of subsets $(I_1, \ldots, I_r)$ of `Fin n`. -/
  blocks : Fin r → Finset (Fin n)
  /-- Pairwise disjointness $I_a \cap I_b = \emptyset$ for $a \ne b$. -/
  pairwiseDisjoint : Pairwise fun a b ↦ Disjoint (blocks a) (blocks b)
  /-- Covering condition $\bigcup_a I_a = [1, n]$. -/
  biUnion_eq_univ : Finset.univ.biUnion blocks = Finset.univ

@[ext]
theorem OrderedPartition.ext {r n : ℕ} {P Q : OrderedPartition r n}
    (h : P.blocks = Q.blocks) : P = Q := by
  cases P; cases Q; simp_all

private noncomputable def orderedPartitionInv {r n : ℕ} (P : OrderedPartition r n) (i : Fin n) :
    Fin r :=
  (Finset.mem_biUnion.mp (P.biUnion_eq_univ.symm ▸ Finset.mem_univ i)).choose

private theorem mem_blocks_orderedPartitionInv {r n : ℕ} (P : OrderedPartition r n) (i : Fin n) :
    i ∈ P.blocks (orderedPartitionInv P i) :=
  (Finset.mem_biUnion.mp (P.biUnion_eq_univ.symm ▸ Finset.mem_univ i)).choose_spec.2

/-- Bijection $\Psi : [1, r]^n \xrightarrow{\sim} OP_r(n)$ sending
$f \mapsto (f^{-1}(1), \ldots, f^{-1}(r))$. -/
noncomputable def orderedPartitionEquiv (r n : ℕ) : (Fin n → Fin r) ≃ OrderedPartition r n where
  toFun f :=
    { blocks := fun a ↦ Finset.univ.filter fun i ↦ f i = a
      pairwiseDisjoint := fun a b hab ↦ Finset.disjoint_left.mpr fun i ha hb ↦
        hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      biUnion_eq_univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨f i, rfl⟩ }
  invFun P := orderedPartitionInv P
  left_inv f := by
    funext i
    have hmem := mem_blocks_orderedPartitionInv
      ({ blocks := fun a ↦ Finset.univ.filter fun j ↦ f j = a
         pairwiseDisjoint := fun a b hab ↦ Finset.disjoint_left.mpr fun j ha hb ↦
           hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
         biUnion_eq_univ := by
           ext j
           simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
           exact ⟨f j, rfl⟩ } : OrderedPartition r n) i
    exact (Finset.mem_filter.mp hmem).2.symm
  right_inv P := by
    ext a i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hspec := mem_blocks_orderedPartitionInv P i
    constructor
    · intro h
      exact h ▸ hspec
    · intro hi
      by_contra hne
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hspec hi

@[simp]
theorem orderedPartitionEquiv_blocks {r n : ℕ} (f : Fin n → Fin r) (a : Fin r) :
    (orderedPartitionEquiv r n f).blocks a = Finset.univ.filter fun i ↦ f i = a := by
  rfl

/-- Equivariance of $\Psi$ under $\mathfrak{S}(n) \times \mathfrak{S}(r)$ (`main.tex:945-949`):
$\Psi(w \cdot ({}^\sigma f))_a = w(f^{-1}(\sigma^{-1}(a)))$. -/
theorem orderedPartitionEquiv_equivariant {r n : ℕ} (w : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin r)) (f : Fin n → Fin r) (a : Fin r) :
    (orderedPartitionEquiv r n (placePerm w (valuePerm σ f))).blocks a =
      ((orderedPartitionEquiv r n f).blocks (σ⁻¹ a)).map w.toEmbedding := by
  ext i
  simp only [orderedPartitionEquiv_blocks, Finset.mem_filter, Finset.mem_univ, true_and,
    placePerm_apply, valuePerm_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨w⁻¹ i, ?_, by simp⟩
    exact (Equiv.eq_symm_apply σ).mpr h
  · rintro ⟨j, hj, rfl⟩
    simp [hj]

/-- Equivalence relation on $[1, r]^n$ for belonging to the same $\mathfrak{S}(r)$-orbit
(`main.tex:951-958`, `main.tex:1858`). -/
def SameSymROrbit {r n : ℕ} (k l : Fin n → Fin r) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), valuePerm σ k = l

theorem sameSymROrbit_refl {r n : ℕ} (k : Fin n → Fin r) : SameSymROrbit k k :=
  ⟨1, valuePerm_one k⟩

theorem sameSymROrbit_symm {r n : ℕ} {k l : Fin n → Fin r} (h : SameSymROrbit k l) :
    SameSymROrbit l k := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, by funext i; simp⟩

theorem sameSymROrbit_trans {r n : ℕ} {k l m : Fin n → Fin r}
    (h₁ : SameSymROrbit k l) (h₂ : SameSymROrbit l m) : SameSymROrbit k m := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, (valuePerm_mul σ₂ σ₁ k).symm⟩

/-- Orbit characterization under $\mathfrak{S}(r)$: $(\ell_1, \ldots, \ell_n)$ lies in the
$\mathfrak{S}(r)$-orbit of $(k_1, \ldots, k_n)$ if and only if $\ell_i = \ell_j \iff k_i = k_j$
for all $i, j$. -/
theorem sameSymROrbit_iff {r n : ℕ} (k l : Fin n → Fin r) :
    SameSymROrbit k l ↔ ∀ i j : Fin n, l i = l j ↔ k i = k j := by
  classical
  constructor
  · rintro ⟨σ, rfl⟩ i j
    exact σ.injective.eq_iff
  · intro hker
    let S : Finset (Fin r) := Finset.univ.image k
    let T : Finset (Fin r) := Finset.univ.image l
    have hwell : ∀ a ∈ S, ∃ b ∈ T, ∀ i : Fin n, k i = a → l i = b := by
      intro a ha
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨l i₀, Finset.mem_image_of_mem l (Finset.mem_univ i₀), fun i hi ↦ ?_⟩
      exact (hker i i₀).mpr hi
    choose g hgT hg_eq using hwell
    have hg_inj : ∀ a₁ ha₁ a₂ ha₂, g a₁ ha₁ = g a₂ ha₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp ha₂
      have hl₁ : l i₁ = g (k i₁) ha₁ := hg_eq (k i₁) ha₁ i₁ rfl
      have hl₂ : l i₂ = g (k i₂) ha₂ := hg_eq (k i₂) ha₂ i₂ rfl
      exact (hker i₁ i₂).mp (hl₁.trans (heq.trans hl₂.symm))
    have hg_surj : ∀ b ∈ T, ∃ a, ∃ ha : a ∈ S, g a ha = b := by
      intro b hb
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hb
      have ha : k i₀ ∈ S := Finset.mem_image_of_mem k (Finset.mem_univ i₀)
      exact ⟨k i₀, ha, (hg_eq (k i₀) ha i₀ rfl).symm⟩
    let eST : ↥S ≃ ↥T := Equiv.ofBijective (fun a ↦ ⟨g a.1 a.2, hgT a.1 a.2⟩)
      ⟨fun a₁ a₂ h ↦ Subtype.ext (hg_inj a₁.1 a₁.2 a₂.1 a₂.2 (congrArg Subtype.val h)),
       fun b ↦ by
         obtain ⟨a, ha, hga⟩ := hg_surj b.1 b.2
         exact ⟨⟨a, ha⟩, Subtype.ext hga⟩⟩
    have hcard : Fintype.card ↥S = Fintype.card ↥T := Fintype.card_congr eST
    have hcard_compl :
        Fintype.card ↥(Sᶜ : Finset (Fin r)) = Fintype.card ↥(Tᶜ : Finset (Fin r)) := by
      simp only [Fintype.card_coe] at hcard ⊢
      have hS := Finset.card_add_card_compl S
      have hT := Finset.card_add_card_compl T
      omega
    let eC : ↥(Sᶜ : Finset (Fin r)) ≃ ↥(Tᶜ : Finset (Fin r)) :=
      Fintype.equivOfCardEq hcard_compl
    let σFun : Fin r → Fin r := fun a ↦
      if ha : a ∈ S then (eST ⟨a, ha⟩).1 else (eC ⟨a, Finset.mem_compl.mpr ha⟩).1
    have hσ_inj : Function.Injective σFun := by
      intro a₁ a₂ heq
      dsimp only [σFun] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact congrArg Subtype.val (eST.injective (Subtype.ext heq))
      · have hmemT : (eST ⟨a₁, h₁⟩).1 ∈ T := (eST ⟨a₁, h₁⟩).2
        have hnmemT : (eC ⟨a₂, Finset.mem_compl.mpr h₂⟩).1 ∉ T :=
          Finset.mem_compl.mp (eC ⟨a₂, Finset.mem_compl.mpr h₂⟩).2
        exact absurd (heq ▸ hmemT) hnmemT
      · have hmemT : (eST ⟨a₂, h₂⟩).1 ∈ T := (eST ⟨a₂, h₂⟩).2
        have hnmemT : (eC ⟨a₁, Finset.mem_compl.mpr h₁⟩).1 ∉ T :=
          Finset.mem_compl.mp (eC ⟨a₁, Finset.mem_compl.mpr h₁⟩).2
        exact absurd (heq.symm ▸ hmemT) hnmemT
      · exact congrArg Subtype.val (eC.injective (Subtype.ext heq))
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨σ, funext fun i ↦ ?_⟩
    have ha : k i ∈ S := Finset.mem_image_of_mem k (Finset.mem_univ i)
    change σFun (k i) = l i
    simp only [σFun, ha, ↓reduceDIte, eST]
    exact (hg_eq (k i) ha i rfl).symm

/-- If $a \in R[t_1, \ldots, t_n]$ is fixed by the simple transposition $s_p$, then
$T_p a = a T_p$. -/
theorem T_mul_eq_mul_T_of_symN_fixed (p : Fin (n - 1)) (a : ↥(polySubalgebra q u hΔ n))
    (ha : symNPolyAction q u hΔ n (transposition p) a = a) :
    T q u hΔ p * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * T q u hΔ p := by
  let c : (Fin n → Fin r) → R := fun k ↦ (idempotentBasis q u hΔ n).repr a k
  have hcoeff : ∀ k : Fin n → Fin r, c (placePerm (transposition p) k) = c k := by
    intro k
    have hact : symNPolyAction q u hΔ n (transposition p) a =
        ∑ m : Fin n → Fin r, c (placePerm (transposition p) m) • bSub q u hΔ m := by
      conv_lhs => rw [← sum_repr_bSub a]
      rw [map_sum]
      simp_rw [map_smul, symNPolyAction_bSub]
      rw [← Equiv.sum_comp (placePermEquiv (transposition p))
        (fun m ↦ c (placePerm (transposition p) m) • bSub q u hΔ m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change c m • bSub q u hΔ (placePerm (transposition p) m) =
        c (placePerm (transposition p) (placePerm (transposition p) m)) •
          bSub q u hΔ (placePerm (transposition p) m)
      rw [placePerm_transposition_self]
    have hrepr_eq := congrArg (fun x ↦ (idempotentBasis q u hΔ n).repr x k) (ha.symm.trans hact)
    exact (hrepr_eq.trans (idempotentBasis_repr_sum_bSub _ k)).symm
  have ha_coe : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      ∑ k : Fin n → Fin r, c k • b q u hΔ k := by
    have h := congrArg (polySubalgebra q u hΔ n).val (sum_repr_bSub a).symm
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul]
    exact congrArg (c k • ·) (coe_bSub k)
  rw [sub_eq_zero.symm, ha_coe, Finset.mul_sum, Finset.sum_mul]
  have hsum2 : ∑ k : Fin n → Fin r, c k • b q u hΔ k * T q u hΔ p =
      ∑ k : Fin n → Fin r, c k • (b q u hΔ (placePerm (transposition p) k) * T q u hΔ p) := by
    refine (Equiv.sum_comp (placePermEquiv (transposition p))
      (fun k ↦ c k • b q u hΔ k * T q u hΔ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change c (placePerm (transposition p) k) •
        b q u hΔ (placePerm (transposition p) k) * T q u hΔ p = _
    rw [hcoeff k, smul_mul_assoc]
  rw [hsum2, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n → Fin r,
      T q u hΔ p * (c k • b q u hΔ k) -
          c k • (b q u hΔ (placePerm (transposition p) k) * T q u hΔ p) =
        ((q : R) - ↑q⁻¹) •
          (c k • (if k (strand p) < k (strandSucc p) then b q u hΔ k else 0) -
            c k • (if k (strandSucc p) < k (strand p) then
              b q u hΔ (placePerm (transposition p) k) else 0)) := by
    intro k
    rw [mul_smul_comm, ← smul_sub, T_mul_b_sub_b_mul_T, smul_comm, smul_sub]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib]
  have hcancel :
      ∑ k : Fin n → Fin r,
          c k • (if k (strandSucc p) < k (strand p) then
            b q u hΔ (placePerm (transposition p) k) else 0) =
        ∑ k : Fin n → Fin r,
          c k • (if k (strand p) < k (strandSucc p) then b q u hΔ k else 0) := by
    refine (Equiv.sum_comp (placePermEquiv (transposition p)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [placePermEquiv, Equiv.coe_fn_mk, hcoeff k, placePerm_transposition_strand,
      placePerm_transposition_strandSucc, placePerm_transposition_self]
  rw [hcancel, sub_self, smul_zero]

end SymmetricActions

end Papers.arxiv_2308_10387
