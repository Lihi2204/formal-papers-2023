module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Generalized Cartesian Symmetry Classes", arXiv:2304.11917, https://arxiv.org/abs/2304.11917.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11917.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Order.SupIndep
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Generalized Cartesian Symmetry Classes: Orbit and Subspace Decompositions

This module formalizes standard Cartesian vectors $e_{ij}$, transporter averaging operators
$T_{sj}$, inner products and norms of standard symmetrized vectors, orbit transversals
$\mathcal{D}$ and $\bar{\mathcal{D}}$, generalized cyclic subspaces $V_{ij}^{\mathfrak{X}}(G)$,
row subspaces $V_i^{\mathfrak{X}}(G)$, and their orthogonal decompositions from Section 2 of
`arXiv:2304.11917`.

## Main declarations

* `Papers.arxiv_2304_11917.singleCoordVec` and `Papers.arxiv_2304_11917.stdCartVec`:
  single-coordinate vectors and the standard Cartesian vectors
  $e_{ij} = (\delta_{1j}e_i, \dots, \delta_{mj}e_i) \in \times^m V$.
* `Papers.arxiv_2304_11917.transSet` and `Papers.arxiv_2304_11917.transAvgOp`:
  the transporter subsets $G_{sj} = \{\sigma \in G \mid \sigma(j) = s\}$ and averaging
  operators $T_{sj} : U \to U$.
* `Papers.arxiv_2304_11917.inner_cartesianSymmetrizer_stdCartVec` and
  `Papers.arxiv_2304_11917.norm_sq_cartesianSymmetrizer_stdCartVec`: inner products and norms of
  standard symmetrized vectors $C_{\mathfrak{X}}(u_k \otimes e_{ij})$.
* `Papers.arxiv_2304_11917.nonvanishingOrbitIndices`,
  `Papers.arxiv_2304_11917.IsOrbitTransversal`,
  `Papers.arxiv_2304_11917.activeOrbitTransversal`: the nonvanishing index set $\Omega$,
  orbit transversals $\mathcal{D}$, and active transversals
  $\bar{\mathcal{D}} = \mathcal{D} \cap \Omega$.
* `Papers.arxiv_2304_11917.cyclicSubspace`, `Papers.arxiv_2304_11917.rowSubspace`,
  `Papers.arxiv_2304_11917.iSupIndep_rowSubspace`,
  `Papers.arxiv_2304_11917.iSupIndep_cyclicSubspace_active`, and
  `Papers.arxiv_2304_11917.biSup_cyclicSubspace_eq_symmClass`: the generalized cyclic
  subspaces $V_{ij}^{\mathfrak{X}}(G)$, row subspaces $V_i^{\mathfrak{X}}(G)$, and their
  orthogonal direct sum decompositions.

## Source correspondence

* `main.tex` (`arXiv:2304.11917`), Section 2:
  standard Cartesian basis vectors $e_{ij}$, Definition of $T_{sj}$,
  Theorem `\label{orthogonal}`, index sets $\Omega_k$, $\Omega$, $\bar{\mathcal{D}}$,
  generalized cyclic subspaces $V_{ij}^{\mathfrak{X}}(G)$, row subspaces $V_i^{\mathfrak{X}}(G)$,
  and orthogonal direct sum decompositions of $V_i^{\mathfrak{X}}(G)$ and $V^{\mathfrak{X}}(G)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexConjugate BigOperators

namespace Papers.arxiv_2304_11917

/-! ### Standard Cartesian vectors $e_{ij}$ and spanning sets -/

section StandardVectors

variable {m n r : ℕ}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V]

/-- The vector in $\times^m V$ having $v \in V$ at coordinate $j$ and $0$ elsewhere. -/
noncomputable def singleCoordVec (v : V) (j : Fin m) : PiLp 2 (fun _ : Fin m => V) :=
  WithLp.toLp 2 (fun p : Fin m => if p = j then v else 0)

theorem singleCoordVec_def (v : V) (j : Fin m) :
    singleCoordVec v j = WithLp.toLp 2 (fun p : Fin m => if p = j then v else 0) :=
  rfl

@[simp]
theorem singleCoordVec_apply (v : V) (j p : Fin m) :
    singleCoordVec v j p = if p = j then v else 0 :=
  rfl

@[simp]
theorem singleCoordVec_zero (j : Fin m) : singleCoordVec (0 : V) j = 0 := by
  ext p
  simp

private lemma piLp_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → PiLp 2 (fun _ : Fin m => V)) (p : Fin m) :
    (∑ j ∈ s, f j) p = ∑ j ∈ s, f j p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Coordinate decomposition of an element of $\times^m V$ into single-coordinate vectors. -/
theorem eq_sum_singleCoordVec (x : PiLp 2 (fun _ : Fin m => V)) :
    x = ∑ j : Fin m, singleCoordVec (x j) j := by
  ext p
  rw [piLp_finset_sum_apply, Finset.sum_eq_single p
    (fun j _ hj => by simp [Ne.symm hj])
    (fun hnot => absurd (Finset.mem_univ p) hnot)]
  simp

/-- Additivity of single-coordinate vectors in the vector slot. -/
theorem singleCoordVec_add (v w : V) (j : Fin m) :
    singleCoordVec (v + w) j = singleCoordVec v j + singleCoordVec w j := by
  ext p
  by_cases hp : p = j <;> simp [hp]

variable [InnerProductSpace ℂ V]

/-- Scalar homogeneity of single-coordinate vectors in the vector slot. -/
theorem singleCoordVec_smul (c : ℂ) (v : V) (j : Fin m) :
    singleCoordVec (c • v) j = c • singleCoordVec v j := by
  ext p
  by_cases hp : p = j <;> simp [hp]

@[simp]
theorem inner_singleCoordVec (v w : V) (j s : Fin m) :
    ⟪singleCoordVec v j, singleCoordVec w s⟫_ℂ = if j = s then ⟪v, w⟫_ℂ else 0 := by
  rw [PiLp.inner_apply]
  by_cases hjs : j = s
  · subst hjs
    rw [ite_eq_left rfl, Finset.sum_eq_single j
      (fun p _ hp => by simp [hp])
      (fun hnot => absurd (Finset.mem_univ j) hnot)]
    simp
  · rw [ite_eq_right hjs]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpj : p = j
    · subst hpj
      simp [hjs]
    · simp [hpj]

@[simp]
theorem cartesianPerm_singleCoordVec (σ : Equiv.Perm (Fin m)) (v : V) (j : Fin m) :
    cartesianPerm V m σ (singleCoordVec v j) = singleCoordVec v (σ j) := by
  ext p
  rw [cartesianPerm_apply, singleCoordVec_apply, singleCoordVec_apply]
  by_cases hp : p = σ j
  · subst hp
    simp
  · have hinv : σ⁻¹ p ≠ j := fun h => hp (by rw [← h]; exact (σ.apply_symm_apply p).symm)
    rw [ite_eq_right hp, ite_eq_right hinv]

/-- The standard Cartesian basis vector $e_{ij} = (\delta_{1j}e_i, \dots, \delta_{mj}e_i)$ in
$\times^m V$ associated with an orthonormal basis $\{e_1, \dots, e_n\}$ of $V$. -/
noncomputable def stdCartVec (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    PiLp 2 (fun _ : Fin m => V) :=
  singleCoordVec (e i) j

theorem stdCartVec_def (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    stdCartVec e i j = singleCoordVec (e i) j :=
  rfl

@[simp]
theorem stdCartVec_apply (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j p : Fin m) :
    stdCartVec e i j p = if p = j then e i else 0 :=
  rfl

@[simp]
theorem inner_stdCartVec (e : OrthonormalBasis (Fin n) ℂ V) (i t : Fin n) (j s : Fin m) :
    ⟪stdCartVec e i j, stdCartVec e t s⟫_ℂ = if j = s ∧ i = t then 1 else 0 := by
  rw [stdCartVec_def, stdCartVec_def, inner_singleCoordVec, e.inner_eq_ite]
  by_cases hjs : j = s <;> by_cases hit : i = t <;> simp [hjs, hit]

@[simp]
theorem cartesianPerm_stdCartVec (e : OrthonormalBasis (Fin n) ℂ V)
    (σ : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    cartesianPerm V m σ (stdCartVec e i j) = stdCartVec e i (σ j) :=
  cartesianPerm_singleCoordVec σ (e i) j

/-- Orthonormality of $\{u_k \otimes e_{ij} \mid k, i, j\}$ in $U \otimes \times^m V$. -/
theorem orthonormal_tmul_stdCartVec (u : OrthonormalBasis (Fin r) ℂ U)
    (e : OrthonormalBasis (Fin n) ℂ V) :
    Orthonormal ℂ (fun x : Fin r × Fin n × Fin m => u x.1 ⊗ₜ[ℂ] stdCartVec e x.2.1 x.2.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨k, i, j⟩ ⟨l, t, p⟩
  rw [TensorProduct.inner_tmul, u.inner_eq_ite, inner_stdCartVec]
  by_cases hkl : k = l <;> by_cases hit : i = t <;> by_cases hjp : j = p <;>
    simp [hkl, hit, hjp]

private lemma singleCoordVec_sum_smul (e : OrthonormalBasis (Fin n) ℂ V)
    (s : Finset (Fin n)) (c : Fin n → ℂ) (j : Fin m) :
    singleCoordVec (∑ i ∈ s, c i • e i) j = ∑ i ∈ s, c i • stdCartVec e i j := by
  ext p
  rw [singleCoordVec_apply, piLp_finset_sum_apply]
  by_cases hp : p = j
  · subst hp
    simp [stdCartVec_apply]
  · simp [hp, stdCartVec_apply]

/-- Spanning property of $\{u_k \otimes e_{ij} \mid k, i, j\}$ for $U \otimes \times^m V$. -/
theorem span_tmul_stdCartVec_eq_top (u : OrthonormalBasis (Fin r) ℂ U)
    (e : OrthonormalBasis (Fin n) ℂ V) :
    Submodule.span ℂ
      (Set.range fun x : Fin r × Fin n × Fin m => u x.1 ⊗ₜ[ℂ] stdCartVec e x.2.1 x.2.2) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul w y =>
    have hw : w = ∑ k : Fin r, ⟪u k, w⟫_ℂ • u k := (u.sum_repr' w).symm
    have hy : y = ∑ i : Fin n, ∑ j : Fin m, ⟪e i, y j⟫_ℂ • stdCartVec e i j := by
      conv_lhs => rw [eq_sum_singleCoordVec y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← singleCoordVec_sum_smul e Finset.univ (fun i => ⟪e i, y j⟫_ℂ) j, e.sum_repr' (y j)]
    have hwy : w ⊗ₜ[ℂ] y =
        (∑ k : Fin r, ⟪u k, w⟫_ℂ • u k) ⊗ₜ[ℂ]
          (∑ i : Fin n, ∑ j : Fin m, ⟪e i, y j⟫_ℂ • stdCartVec e i j) := by
      rw [← hw, ← hy]
    rw [hwy, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(k, i, j), rfl⟩))
  | add z₁ z₂ hz₁ hz₂ =>
    exact Submodule.add_mem _ (hz₁ trivial) (hz₂ trivial)

/-- The generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$ is spanned by the generalized
Cartesian standard symmetrized vectors $C_{\mathfrak{X}}(u_k \otimes e_{ij})$. -/
theorem symmClass_eq_span_stdCartVec {G : Subgroup (Equiv.Perm (Fin m))}
    (X : Representation ℂ G U) (u : OrthonormalBasis (Fin r) ℂ U)
    (e : OrthonormalBasis (Fin n) ℂ V) :
    symmClass X V =
      Submodule.span ℂ (Set.range fun x : Fin r × Fin n × Fin m =>
        cartesianSymmetrizer X V (u x.1 ⊗ₜ[ℂ] stdCartVec e x.2.1 x.2.2)) := by
  have hmap :
      (⊤ : Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V))).map (cartesianSymmetrizer X V) =
        symmClass X V := by
    rw [symmClass_def, Submodule.map_top]
  rw [← hmap, ← span_tmul_stdCartVec_eq_top u e, Submodule.map_span, ← Set.range_comp]
  rfl

end StandardVectors

/-! ### Transporter operators $T_{sj}$ and inner-product orthogonality -/

section TransporterOperators

variable {m n r : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The transporter subset $G_{sj} = \{\sigma \in G \mid \sigma(j) = s\}$. -/
noncomputable def transSet (G : Subgroup (Equiv.Perm (Fin m))) (s j : Fin m) : Finset G :=
  (subgroupFinset (⊤ : Subgroup G)).filter fun σ : G => (σ : Equiv.Perm (Fin m)) j = s

theorem transSet_def (G : Subgroup (Equiv.Perm (Fin m))) (s j : Fin m) :
    transSet G s j =
      (subgroupFinset (⊤ : Subgroup G)).filter fun σ : G => (σ : Equiv.Perm (Fin m)) j = s :=
  rfl

@[simp]
theorem mem_transSet (G : Subgroup (Equiv.Perm (Fin m))) (s j : Fin m) (σ : G) :
    σ ∈ transSet G s j ↔ (σ : Equiv.Perm (Fin m)) j = s := by
  rw [transSet_def, Finset.mem_filter, mem_subgroupFinset]
  simp

/-- Self-transporter equals the stabilizer subgroup: $G_{jj} = G_j$. -/
theorem transSet_self_eq_stabilizer (G : Subgroup (Equiv.Perm (Fin m))) (j : Fin m) :
    transSet G j j = subgroupFinset (MulAction.stabilizer G j) := by
  ext σ
  simp [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]

theorem transSet_nonempty_iff_mem_orbit (G : Subgroup (Equiv.Perm (Fin m))) (s j : Fin m) :
    (transSet G s j).Nonempty ↔ s ∈ MulAction.orbit G j := by
  simp only [Finset.Nonempty, mem_transSet, MulAction.mem_orbit_iff, Subgroup.smul_def,
    Equiv.Perm.smul_def]

/-- Every nonempty transporter $G_{sj}$ has cardinality $|G_j|$. -/
theorem card_transSet_of_mem_orbit (G : Subgroup (Equiv.Perm (Fin m))) {s j : Fin m}
    (hs : s ∈ MulAction.orbit G j) :
    (transSet G s j).card = Nat.card (MulAction.stabilizer G j) := by
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp hs
  have hτj : (τ : Equiv.Perm (Fin m)) j = s := hτ
  rw [← card_subgroupFinset (MulAction.stabilizer G j)]
  refine Finset.card_nbij' (fun σ => τ⁻¹ * σ) (fun μ => τ * μ)
    (fun σ hσ => ?_) (fun μ hμ => ?_)
    (fun σ _ => mul_inv_cancel_left τ σ) (fun μ _ => inv_mul_cancel_left τ μ)
  · rw [Finset.mem_coe, mem_transSet] at hσ
    rw [Finset.mem_coe, mem_subgroupFinset, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
      Equiv.Perm.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ, ← hτj]
    exact (τ : Equiv.Perm (Fin m)).symm_apply_apply j
  · rw [Finset.mem_coe, mem_subgroupFinset, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
      Equiv.Perm.smul_def] at hμ
    rw [Finset.mem_coe, mem_transSet, Subgroup.coe_mul, Equiv.Perm.mul_apply, hμ, hτj]

/-- For $s, j \in \{1, \dots, m\}$, the linear operator $T_{sj} : U \to U$ defined by
$T_{sj} = \frac{1}{|G_{sj}|} \sum_{\sigma \in G_{sj}} \mathfrak{X}(\sigma)$ when
$G_{sj} \neq \emptyset$, and $T_{sj} = 0$ when $G_{sj} = \emptyset$. -/
noncomputable def transAvgOp (X : Representation ℂ G U) (s j : Fin m) : U →ₗ[ℂ] U :=
  if (transSet G s j).Nonempty then
    (1 / ((transSet G s j).card : ℂ)) • ∑ σ ∈ transSet G s j, X σ
  else 0

theorem transAvgOp_def (X : Representation ℂ G U) (s j : Fin m) :
    transAvgOp X s j =
      if (transSet G s j).Nonempty then
        (1 / ((transSet G s j).card : ℂ)) • ∑ σ ∈ transSet G s j, X σ
      else 0 :=
  rfl

/-- Vanishing of $T_{sj}$ when $s$ does not lie in the $G$-orbit of $j$. -/
theorem transAvgOp_of_not_mem_orbit (X : Representation ℂ G U) {s j : Fin m}
    (hs : s ∉ MulAction.orbit G j) :
    transAvgOp X s j = 0 := by
  have hnot : ¬ (transSet G s j).Nonempty := by
    rwa [transSet_nonempty_iff_mem_orbit]
  rw [transAvgOp_def]
  exact ite_eq_right hnot

/-- The diagonal transporter operator $T_{jj}$ equals the stabilizer projection $T_j$. -/
theorem transAvgOp_self_eq_stabilizerProj (X : Representation ℂ G U) (j : Fin m) :
    transAvgOp X j j = stabilizerProj X j := by
  have hne : (transSet G j j).Nonempty :=
    (transSet_nonempty_iff_mem_orbit G j j).mpr (MulAction.mem_orbit_self j)
  rw [transAvgOp_def, ite_eq_left hne, stabilizerProj_def, transSet_self_eq_stabilizer,
    card_subgroupFinset]

/-- Unnormalized transporter sum:
$|G_{sj}| \cdot T_{sj} = \sum_{\sigma \in G_{sj}} \mathfrak{X}(\sigma)$. -/
theorem card_transSet_smul_transAvgOp (X : Representation ℂ G U) (s j : Fin m) :
    ((transSet G s j).card : ℂ) • transAvgOp X s j = ∑ σ ∈ transSet G s j, X σ := by
  by_cases hne : (transSet G s j).Nonempty
  · rw [transAvgOp_def, ite_eq_left hne, smul_smul]
    have hpos : 0 < (transSet G s j).card := Finset.Nonempty.card_pos hne
    have hcard : ((transSet G s j).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [mul_one_div_cancel hcard, one_smul]
  · rw [transAvgOp_def, ite_eq_right hne, smul_zero]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- General single-coordinate inner product identity for generalized Cartesian symmetrized
vectors $C_{\mathfrak{X}}(u \otimes x_j^*)$ and $C_{\mathfrak{X}}(v \otimes y_s^*)$. -/
theorem inner_cartesianSymmetrizer_singleCoordVec (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (u v : U) (x y : V) (j s : Fin m) [Decidable (s ∈ MulAction.orbit G j)] :
    ⟪cartesianSymmetrizer X V (u ⊗ₜ[ℂ] singleCoordVec x j),
      cartesianSymmetrizer X V (v ⊗ₜ[ℂ] singleCoordVec y s)⟫_ℂ =
      if s ∈ MulAction.orbit G j then
        ⟪x, y⟫_ℂ * (((transSet G s j).card : ℂ) / (Nat.card G : ℂ)) *
          ⟪transAvgOp X s j u, v⟫_ℂ
      else 0 := by
  rw [inner_cartesianSymmetrizer_left X hX V, inner_cartesianSymmetrizer_tmul]
  set A : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun p q => ⟪singleCoordVec y s q, singleCoordVec x j p⟫_ℂ
  have htrace :
      generalizedTrace X A u = ⟪y, x⟫_ℂ • ∑ σ ∈ transSet G s j, X σ u := by
    rw [generalizedTrace_apply]
    have hinner : ∀ σ : G,
        (∑ p : Fin m, A p ((σ : Equiv.Perm (Fin m)) p)) =
          if (σ : Equiv.Perm (Fin m)) j = s then ⟪y, x⟫_ℂ else 0 := by
      intro σ
      simp only [A, Matrix.of_apply, singleCoordVec_apply]
      rw [Finset.sum_eq_single j
        (fun p _ hp => by simp [hp])
        (fun hnot => absurd (Finset.mem_univ j) hnot)]
      by_cases hσ : (σ : Equiv.Perm (Fin m)) j = s
      · simp [hσ]
      · simp [hσ]
    simp_rw [hinner, ite_smul, zero_smul, ← Finset.sum_filter]
    have hfilt : (subgroupFinset (⊤ : Subgroup G)).filter
        (fun σ : G => (σ : Equiv.Perm (Fin m)) j = s) = transSet G s j :=
      rfl
    rw [hfilt, Finset.smul_sum]
  rw [htrace, ← LinearMap.sum_apply, ← card_transSet_smul_transAvgOp X s j, LinearMap.smul_apply,
    smul_smul, inner_smul_left, starRingEnd_apply, star_mul, star_natCast]
  change 1 / (Nat.card G : ℂ) *
      ((transSet G s j).card * (starRingEnd ℂ) ⟪y, x⟫_ℂ * ⟪transAvgOp X s j u, v⟫_ℂ) = _
  rw [inner_conj_symm]
  by_cases hs : s ∈ MulAction.orbit G j
  · rw [ite_eq_left hs]
    ring
  · rw [ite_eq_right hs, transAvgOp_of_not_mem_orbit X hs, LinearMap.zero_apply, inner_zero_left,
      mul_zero, mul_zero]

/-- Inner product of two generalized Cartesian standard symmetrized vectors
$C_{\mathfrak{X}}(u_k \otimes e_{ij})$ and $C_{\mathfrak{X}}(u_l \otimes e_{ts})$. -/
theorem inner_cartesianSymmetrizer_stdCartVec (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (u : OrthonormalBasis (Fin r) ℂ U) (e : OrthonormalBasis (Fin n) ℂ V)
    (k l : Fin r) (i t : Fin n) (j s : Fin m) [Decidable (s ∈ MulAction.orbit G j)] :
    ⟪cartesianSymmetrizer X V (u k ⊗ₜ[ℂ] stdCartVec e i j),
      cartesianSymmetrizer X V (u l ⊗ₜ[ℂ] stdCartVec e t s)⟫_ℂ =
      if s ∈ MulAction.orbit G j then
        (if i = t then (1 : ℂ) else 0) *
          (((transSet G s j).card : ℂ) / (Nat.card G : ℂ)) *
          ⟪transAvgOp X s j (u k), u l⟫_ℂ
      else 0 := by
  rw [stdCartVec_def, stdCartVec_def, inner_cartesianSymmetrizer_singleCoordVec X hX,
    e.inner_eq_ite]

/-- Norm-squared formula for standard symmetrized vectors:
$\|C_{\mathfrak{X}}(w \otimes e_{ij})\|^2 = \frac{1}{[G : G_j]} \|T_j w\|^2$. -/
theorem norm_sq_cartesianSymmetrizer_stdCartVec (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (w : U) (i : Fin n) (j : Fin m) :
    ‖cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j)‖ ^ 2 =
      (1 / ((MulAction.stabilizer G j).index : ℝ)) * ‖stabilizerProj X j w‖ ^ 2 := by
  classical
  have heii : ⟪e i, e i⟫_ℂ = 1 := by
    rw [e.inner_eq_ite, ite_eq_left rfl]
  have hC : (⟪cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j),
      cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j)⟫_ℂ : ℂ) =
      (((Nat.card (MulAction.stabilizer G j) : ℂ) / (Nat.card G : ℂ)) *
        ⟪stabilizerProj X j w, w⟫_ℂ) := by
    rw [stdCartVec_def, inner_cartesianSymmetrizer_singleCoordVec X hX,
      ite_eq_left (MulAction.mem_orbit_self j), heii, one_mul,
      transAvgOp_self_eq_stabilizerProj, transSet_self_eq_stabilizer, card_subgroupFinset]
  have hT : ⟪stabilizerProj X j w, w⟫_ℂ =
      ⟪stabilizerProj X j w, stabilizerProj X j w⟫_ℂ := by
    have hsym := stabilizerProj_isSymmetric X hX j
    have hidem : stabilizerProj X j (stabilizerProj X j w) = stabilizerProj X j w := by
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun (stabilizerProj_idem X hX j) w
    rw [← hsym (stabilizerProj X j w) w, hidem]
  rw [hT, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hC
  have hreal :
      ((‖cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j)‖ ^ 2 : ℝ) : ℂ) =
        (((Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ)) *
          ‖stabilizerProj X j w‖ ^ 2 : ℝ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
    exact hC
  have hreal' := Complex.ofReal_injective hreal
  have hidx : ((MulAction.stabilizer G j).index : ℝ) *
      (Nat.card (MulAction.stabilizer G j) : ℝ) = (Nat.card G : ℝ) := by
    exact_mod_cast Subgroup.index_mul_card (MulAction.stabilizer G j)
  have hstab_ne : (Nat.card (MulAction.stabilizer G j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hidx_ne : ((MulAction.stabilizer G j).index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  rw [hreal']
  congr 1
  field_simp [hidx_ne, hstab_ne]
  rw [mul_comm, hidx]

theorem cartesianSymmetrizer_stdCartVec_eq_zero_iff (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (w : U) (i : Fin n) (j : Fin m) :
    cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j) = 0 ↔ stabilizerProj X j w = 0 := by
  have hnorm := norm_sq_cartesianSymmetrizer_stdCartVec X hX e w i j
  have hpos : (0 : ℝ) < 1 / ((MulAction.stabilizer G j).index : ℝ) := by
    have hidx : (0 : ℝ) < ((MulAction.stabilizer G j).index : ℝ) :=
      Nat.cast_pos.mpr Subgroup.index_pos
    positivity
  constructor
  · intro hz
    rw [hz, norm_zero, zero_pow two_ne_zero] at hnorm
    have hmul : (1 / ((MulAction.stabilizer G j).index : ℝ)) * ‖stabilizerProj X j w‖ ^ 2 = 0 :=
      hnorm.symm
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hz
    rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hnorm
    exact hnorm

end TransporterOperators

/-! ### Orbit sets $\Omega_k, \Omega, \bar{\mathcal{D}}$ and generalized cyclic subspaces -/

section OrbitDecomposition

variable {m n r : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The set $\Omega_k = \{1 \le j \le m \mid T_j u_k \neq 0\}$ for a basis vector $u_k \in U$. -/
noncomputable def nonvanishingIndicesFor (X : Representation ℂ G U)
    (u : OrthonormalBasis (Fin r) ℂ U) (k : Fin r) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j => stabilizerProj X j (u k) ≠ 0) (Classical.decPred _) Finset.univ

theorem nonvanishingIndicesFor_def (X : Representation ℂ G U)
    (u : OrthonormalBasis (Fin r) ℂ U) (k : Fin r) :
    nonvanishingIndicesFor X u k =
      @Finset.filter (Fin m) (fun j => stabilizerProj X j (u k) ≠ 0)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
theorem mem_nonvanishingIndicesFor (X : Representation ℂ G U)
    (u : OrthonormalBasis (Fin r) ℂ U) (k : Fin r) (j : Fin m) :
    j ∈ nonvanishingIndicesFor X u k ↔ stabilizerProj X j (u k) ≠ 0 := by
  rw [nonvanishingIndicesFor_def,
    @Finset.mem_filter (Fin m) (fun j => stabilizerProj X j (u k) ≠ 0)
      (Classical.decPred _) Finset.univ j,
    and_iff_right (Finset.mem_univ j)]

/-- The set $\Omega = \{1 \le j \le m \mid T_j \neq 0\} = \bigcup_{k=1}^r \Omega_k$. -/
noncomputable def nonvanishingOrbitIndices (X : Representation ℂ G U) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j => stabilizerProj X j ≠ 0) (Classical.decPred _) Finset.univ

theorem nonvanishingOrbitIndices_def (X : Representation ℂ G U) :
    nonvanishingOrbitIndices X =
      @Finset.filter (Fin m) (fun j => stabilizerProj X j ≠ 0)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
theorem mem_nonvanishingOrbitIndices (X : Representation ℂ G U) (j : Fin m) :
    j ∈ nonvanishingOrbitIndices X ↔ stabilizerProj X j ≠ 0 := by
  rw [nonvanishingOrbitIndices_def,
    @Finset.mem_filter (Fin m) (fun j => stabilizerProj X j ≠ 0)
      (Classical.decPred _) Finset.univ j,
    and_iff_right (Finset.mem_univ j)]

/-- Expresses $\Omega = \{j \mid T_j \neq 0\}$ as the union $\bigcup_k \Omega_k$. -/
theorem nonvanishingOrbitIndices_eq_biUnion (X : Representation ℂ G U)
    (u : OrthonormalBasis (Fin r) ℂ U) :
    nonvanishingOrbitIndices X =
      (Finset.univ : Finset (Fin r)).biUnion (nonvanishingIndicesFor X u) := by
  ext j
  simp only [mem_nonvanishingOrbitIndices, Finset.mem_biUnion, Finset.mem_univ,
    mem_nonvanishingIndicesFor, true_and, ne_eq, LinearMap.ext_iff, LinearMap.zero_apply,
    not_forall]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hnone
    push Not at hnone
    apply hw
    rw [← u.sum_repr' w, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, hnone k, smul_zero]
  · rintro ⟨k, hk⟩
    exact ⟨u k, hk⟩

/-- Character sum criterion for $\Omega$:
$j \in \Omega$ iff $\sum_{\sigma \in G_j} \chi(\sigma) \neq 0$. -/
theorem mem_nonvanishingOrbitIndices_iff_sum_char_ne_zero [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (j : Fin m) :
    j ∈ nonvanishingOrbitIndices X ↔
      (∑ σ ∈ subgroupFinset (MulAction.stabilizer G j), X.character σ) ≠ 0 := by
  have hrank := finrank_range_stabilizerProj_eq X hX j
  have hcard : (1 / (Nat.card (MulAction.stabilizer G j) : ℂ)) ≠ 0 := by
    have hpos : (Nat.card (MulAction.stabilizer G j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact one_div_ne_zero hpos
  rw [mem_nonvanishingOrbitIndices, ne_eq, ← LinearMap.range_eq_bot,
    ← Submodule.finrank_eq_zero, ← Nat.cast_eq_zero (R := ℂ), hrank, mul_eq_zero,
    or_iff_right hcard]
  rfl

/-- Stabilizer projections $T_s$ and $T_j$ are conjugate via $\mathfrak{X}(\tau)$ when
$s \in \mathrm{Orb}_G(j)$. -/
theorem stabilizerProj_conj_of_mem_orbit (X : Representation ℂ G U) {s j : Fin m}
    (hs : s ∈ MulAction.orbit G j) :
    ∃ τ : G, stabilizerProj X s = X τ ∘ₗ stabilizerProj X j ∘ₗ X τ⁻¹ := by
  obtain ⟨τ, rfl⟩ := hs
  refine ⟨τ, ?_⟩
  rw [stabilizerProj_def, stabilizerProj_def]
  have hcard : Nat.card (MulAction.stabilizer G (τ • j)) =
      Nat.card (MulAction.stabilizer G j) := by
    rw [← card_subgroupFinset, ← card_subgroupFinset]
    refine Finset.card_nbij' (fun μ => τ⁻¹ * μ * τ) (fun ν => τ * ν * τ⁻¹)
      (fun μ hμ => ?_) (fun ν hν => ?_)
      (fun μ _ => by simp [mul_assoc]) (fun ν _ => by simp [mul_assoc])
    · rw [Finset.mem_coe, mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hμ ⊢
      rw [mul_smul, mul_smul, hμ, inv_smul_smul]
    · rw [Finset.mem_coe, mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hν ⊢
      rw [mul_smul, mul_smul, inv_smul_smul, hν]
  rw [hcard, LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  ext u
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_nbij' (fun μ => τ⁻¹ * μ * τ) (fun ν => τ * ν * τ⁻¹)
    (fun μ hμ => ?_) (fun ν hν => ?_)
    (fun μ _ => by simp [mul_assoc]) (fun ν _ => by simp [mul_assoc]) fun μ _ => ?_
  · rw [mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hμ ⊢
    rw [mul_smul, mul_smul, hμ, inv_smul_smul]
  · rw [mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hν ⊢
    rw [mul_smul, mul_smul, inv_smul_smul, hν]
  · simp only [← mul_apply_eq_comp, ← map_mul]
    group

/-- Membership in $\Omega$ is invariant along $G$-orbits. -/
theorem mem_nonvanishingOrbitIndices_of_mem_orbit (X : Representation ℂ G U) {s j : Fin m}
    (hs : s ∈ MulAction.orbit G j) :
    s ∈ nonvanishingOrbitIndices X ↔ j ∈ nonvanishingOrbitIndices X := by
  obtain ⟨τ, hconj⟩ := stabilizerProj_conj_of_mem_orbit X hs
  have hcancel : ∀ x : U, X τ⁻¹ (X τ x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  simp only [mem_nonvanishingOrbitIndices, hconj, ne_eq]
  constructor
  · intro hne hj
    apply hne
    rw [hj, LinearMap.zero_comp, LinearMap.comp_zero]
  · intro hne hs0
    apply hne
    ext u
    have h1 := LinearMap.congr_fun hs0 (X τ u)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hcancel] at h1
    have h2 : X τ⁻¹ (X τ (stabilizerProj X j u)) = X τ⁻¹ 0 := congrArg (X τ⁻¹) h1
    rwa [hcancel, map_zero] at h2

/-- A subset $\mathcal{D} \subseteq \{1, \dots, m\}$ is an orbit transversal for $G$ if it meets
every $G$-orbit in a unique representative. -/
def IsOrbitTransversal (G : Subgroup (Equiv.Perm (Fin m))) (D : Finset (Fin m)) : Prop :=
  (∀ j : Fin m, ∃ d ∈ D, d ∈ MulAction.orbit G j) ∧
    (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ∈ MulAction.orbit G d₂ → d₁ = d₂)

/-- Every index $j$ lies in the $G$-orbit of a unique element of an orbit transversal $D$. -/
theorem IsOrbitTransversal.exists_unique_rep {G : Subgroup (Equiv.Perm (Fin m))}
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) (j : Fin m) :
    ∃! d, d ∈ D ∧ d ∈ MulAction.orbit G j := by
  obtain ⟨d, hd, hdj⟩ := hD.1 j
  refine ⟨d, ⟨hd, hdj⟩, fun d' ⟨hd', hd'j⟩ => hD.2 d' hd' d hd ?_⟩
  rw [MulAction.mem_orbit_iff] at hdj hd'j ⊢
  rcases hdj with ⟨τ, hτ⟩
  rcases hd'j with ⟨μ, hμ⟩
  exact ⟨μ * τ⁻¹, by rw [mul_smul, ← hτ, inv_smul_smul, hμ]⟩

/-- A canonical system of orbit representatives $\mathcal{D}$ for the action of $G$ on
$\{1, \dots, m\}$. -/
noncomputable def canonicalOrbitTransversal (G : Subgroup (Equiv.Perm (Fin m))) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin m)).image
    (fun j => Quotient.out (Quotient.mk (MulAction.orbitRel G (Fin m)) j))

theorem mem_canonicalOrbitTransversal (G : Subgroup (Equiv.Perm (Fin m))) (d : Fin m) :
    d ∈ canonicalOrbitTransversal G ↔
      ∃ j : Fin m, Quotient.out (Quotient.mk (MulAction.orbitRel G (Fin m)) j) = d := by
  rw [canonicalOrbitTransversal, Finset.mem_image]
  simp

/-- `canonicalOrbitTransversal G` is an orbit transversal for $G$. -/
theorem isOrbitTransversal_canonicalOrbitTransversal (G : Subgroup (Equiv.Perm (Fin m))) :
    IsOrbitTransversal G (canonicalOrbitTransversal G) := by
  constructor
  · intro j
    refine ⟨Quotient.out (Quotient.mk (MulAction.orbitRel G (Fin m)) j),
      (mem_canonicalOrbitTransversal G _).mpr ⟨j, rfl⟩, ?_⟩
    exact @Quotient.exact _ (MulAction.orbitRel G (Fin m)) _ _
      (@Quotient.out_eq _ (MulAction.orbitRel G (Fin m))
        (Quotient.mk (MulAction.orbitRel G (Fin m)) j))
  · intro d₁ hd₁ d₂ hd₂ horb
    rw [mem_canonicalOrbitTransversal] at hd₁ hd₂
    rcases hd₁ with ⟨j₁, rfl⟩
    rcases hd₂ with ⟨j₂, rfl⟩
    have hq :
        Quotient.mk (MulAction.orbitRel G (Fin m)) j₁ =
          Quotient.mk (MulAction.orbitRel G (Fin m)) j₂ := by
      rw [← @Quotient.out_eq _ (MulAction.orbitRel G (Fin m))
          (Quotient.mk (MulAction.orbitRel G (Fin m)) j₁),
        ← @Quotient.out_eq _ (MulAction.orbitRel G (Fin m))
          (Quotient.mk (MulAction.orbitRel G (Fin m)) j₂)]
      exact Quotient.sound horb
    rw [hq]

/-- The active transversal $\bar{\mathcal{D}} = \mathcal{D} \cap \Omega$ consisting of orbit
representatives $j \in \mathcal{D}$ with $T_j \neq 0$. -/
noncomputable def activeOrbitTransversal (X : Representation ℂ G U) (D : Finset (Fin m)) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j => j ∈ nonvanishingOrbitIndices X) (Classical.decPred _) D

theorem activeOrbitTransversal_def (X : Representation ℂ G U) (D : Finset (Fin m)) :
    activeOrbitTransversal X D =
      @Finset.filter (Fin m) (fun j => j ∈ nonvanishingOrbitIndices X) (Classical.decPred _) D :=
  rfl

@[simp]
theorem mem_activeOrbitTransversal (X : Representation ℂ G U) (D : Finset (Fin m)) (j : Fin m) :
    j ∈ activeOrbitTransversal X D ↔ j ∈ D ∧ j ∈ nonvanishingOrbitIndices X := by
  rw [activeOrbitTransversal_def,
    @Finset.mem_filter (Fin m) (fun j => j ∈ nonvanishingOrbitIndices X) (Classical.decPred _) D j]

/-- The generalized cyclic subspace $V_{ij}^{\mathfrak{X}}(G) =
\langle C_{\mathfrak{X}}(u \otimes e_{ij}) \mid u \in U \rangle$. -/
noncomputable def cyclicSubspace (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  Submodule.span ℂ (Set.range fun w : U => cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j))

theorem cyclicSubspace_def (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    cyclicSubspace X e i j =
      Submodule.span ℂ
        (Set.range fun w : U => cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j)) :=
  rfl

/-- Every generator $C_{\mathfrak{X}}(w \otimes e_{ij})$ lies in $V_{ij}^{\mathfrak{X}}(G)$. -/
theorem cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (w : U) (i : Fin n) (j : Fin m) :
    cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j) ∈ cyclicSubspace X e i j :=
  Submodule.subset_span ⟨w, rfl⟩

/-- Each generalized cyclic subspace $V_{ij}^{\mathfrak{X}}(G)$ is contained in
$V^{\mathfrak{X}}(G)$. -/
theorem cyclicSubspace_le_symmClass (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    cyclicSubspace X e i j ≤ symmClass X V := by
  rw [cyclicSubspace_def, Submodule.span_le]
  rintro z ⟨w, rfl⟩
  exact cartesianSymmetrizer_mem_symmClass X V _

/-- Basis spanning form $V_{ij}^{\mathfrak{X}}(G) =
\langle C_{\mathfrak{X}}(u_k \otimes e_{ij}) \mid 1 \le k \le r \rangle$. -/
theorem cyclicSubspace_eq_span_basis (X : Representation ℂ G U)
    (u : OrthonormalBasis (Fin r) ℂ U) (e : OrthonormalBasis (Fin n) ℂ V)
    (i : Fin n) (j : Fin m) :
    cyclicSubspace X e i j =
      Submodule.span ℂ
        (Set.range fun k : Fin r => cartesianSymmetrizer X V (u k ⊗ₜ[ℂ] stdCartVec e i j)) := by
  apply le_antisymm
  · rw [cyclicSubspace_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_range] at hz
    rcases hz with ⟨w, rfl⟩
    have hw : w = ∑ k : Fin r, ⟪u k, w⟫_ℂ • u k := (u.sum_repr' w).symm
    rw [hw, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro z ⟨k, rfl⟩
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e (u k) i j

/-- Generalized cyclic subspaces agree along each $G$-orbit:
if $s \in \mathrm{Orb}_G(j)$ then $V_{ij}^{\mathfrak{X}}(G) = V_{is}^{\mathfrak{X}}(G)$. -/
theorem cyclicSubspace_eq_of_mem_orbit (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) {j s : Fin m}
    (hs : s ∈ MulAction.orbit G j) :
    cyclicSubspace X e i j = cyclicSubspace X e i s := by
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp hs
  have hτj : (τ : Equiv.Perm (Fin m)) j = s := hτ
  apply le_antisymm
  · rw [cyclicSubspace_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_range] at hz
    rcases hz with ⟨w, rfl⟩
    have hcomm := cartesianSymmetrizer_tmul_cartesianPerm_symm X τ w (stdCartVec e i s)
    conv_lhs at hcomm =>
      rw [Subgroup.coe_inv, cartesianPerm_stdCartVec, ← hτj, Equiv.Perm.inv_def,
        (τ : Equiv.Perm (Fin m)).symm_apply_apply]
    rw [hcomm]
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e (X τ w) i s
  · rw [cyclicSubspace_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_range] at hz
    rcases hz with ⟨w, rfl⟩
    have hcomm :
        cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i s) =
          cartesianSymmetrizer X V (X τ⁻¹ w ⊗ₜ[ℂ] stdCartVec e i j) := by
      rw [← hτj, ← cartesianPerm_stdCartVec, cartesianSymmetrizer_tmul_cartesianPerm]
    rw [hcomm]
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e (X τ⁻¹ w) i j

/-- Orbit-spanning characterization for an irreducible representation $\mathfrak{X}$ and any
nonzero $u_0 \in U$: $V_{ij}^{\mathfrak{X}}(G)$ is spanned by
$C_{\mathfrak{X}}(u_0 \otimes e_{i,\sigma(j)})$ for $\sigma \in G$. -/
theorem cyclicSubspace_eq_span_orbit (X : Representation ℂ G U) [X.IsIrreducible]
    (e : OrthonormalBasis (Fin n) ℂ V) {u₀ : U} (hu₀ : u₀ ≠ 0) (i : Fin n) (j : Fin m) :
    cyclicSubspace X e i j =
      Submodule.span ℂ (Set.range fun σ : G =>
        cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i ((σ : Equiv.Perm (Fin m)) j))) := by
  have hspanU : Submodule.span ℂ (Set.range fun σ : G => X σ u₀) = ⊤ := by
    let S : Submodule ℂ U := Submodule.span ℂ (Set.range fun σ : G => X σ u₀)
    have hinv : ∀ σ : G, ∀ x ∈ S, X σ x ∈ S := by
      intro σ x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨τ, rfl⟩ := hy
        rw [← mul_apply_eq_comp, ← map_mul]
        exact Submodule.subset_span ⟨σ * τ, rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [map_smul]
        exact Submodule.smul_mem _ c hx
    let Ssub : Subrepresentation X := ⟨S, hinv⟩
    rcases eq_bot_or_eq_top Ssub with hbot | htop
    · exfalso
      have hmem : u₀ ∈ Ssub := Submodule.subset_span ⟨1, by simp⟩
      rw [hbot] at hmem
      exact hu₀ hmem
    · rw [eq_top_iff]
      intro x _
      exact (htop ▸ trivial : x ∈ Ssub)
  apply le_antisymm
  · rw [cyclicSubspace_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_range] at hz
    rcases hz with ⟨w, rfl⟩
    have hw : w ∈ Submodule.span ℂ (Set.range fun σ : G => X σ u₀) := hspanU ▸ trivial
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rw [Set.mem_range] at hy
      rcases hy with ⟨σ, rfl⟩
      have hcomm := cartesianSymmetrizer_tmul_cartesianPerm_symm X σ u₀ (stdCartVec e i j)
      rw [Subgroup.coe_inv, cartesianPerm_stdCartVec] at hcomm
      rw [← hcomm]
      exact Submodule.subset_span ⟨σ⁻¹, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [TensorProduct.add_tmul, map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [← TensorProduct.smul_tmul', map_smul]
      exact Submodule.smul_mem _ c hx
  · rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_range] at hz
    rcases hz with ⟨σ, rfl⟩
    rw [← cartesianPerm_stdCartVec, cartesianSymmetrizer_tmul_cartesianPerm]
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e (X σ⁻¹ u₀) i j

/-- Vanishing of $V_{ij}^{\mathfrak{X}}(G)$ when $j \notin \Omega$. -/
theorem cyclicSubspace_eq_bot_of_not_mem (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) {j : Fin m}
    (hj : j ∉ nonvanishingOrbitIndices X) :
    cyclicSubspace X e i j = ⊥ := by
  rw [mem_nonvanishingOrbitIndices, not_not] at hj
  rw [cyclicSubspace_def, Submodule.span_eq_bot]
  rintro z ⟨w, rfl⟩
  rw [cartesianSymmetrizer_stdCartVec_eq_zero_iff X hX, hj, LinearMap.zero_apply]

/-- Generalized cyclic subspaces $V_{ij}^{\mathfrak{X}}(G)$ and $V_{is}^{\mathfrak{X}}(G)$ are
orthogonal whenever $s \notin \mathrm{Orb}_G(j)$. -/
theorem orthogonal_cyclicSubspace_of_not_mem_orbit (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) {j s : Fin m}
    (hs : s ∉ MulAction.orbit G j) :
    cyclicSubspace X e i j ⟂ cyclicSubspace X e i s := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro z hz w hw
  rw [cyclicSubspace_def] at hz hw
  induction hz using Submodule.span_induction with
  | mem y₁ hy₁ =>
    obtain ⟨u₁, rfl⟩ := hy₁
    induction hw using Submodule.span_induction with
    | mem y₂ hy₂ =>
      obtain ⟨u₂, rfl⟩ := hy₂
      rw [inner_cartesianSymmetrizer_left X hX V, inner_cartesianSymmetrizer_tmul]
      have hzero :
          generalizedTrace X (Matrix.of fun p q =>
            ⟪stdCartVec e i s q, stdCartVec e i j p⟫_ℂ) u₁ = 0 := by
        simp only [generalizedTrace_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hsum : (∑ p : Fin m, ⟪stdCartVec e i s ((σ : Equiv.Perm (Fin m)) p),
            stdCartVec e i j p⟫_ℂ) = 0 := by
          rw [Finset.sum_eq_zero]
          intro p _
          rw [stdCartVec_apply, stdCartVec_apply]
          by_cases hpj : p = j
          · subst hpj
            have hne : (σ : Equiv.Perm (Fin m)) p ≠ s := fun h =>
              hs ⟨σ, by simp [Subgroup.smul_def, Equiv.Perm.smul_def, h]⟩
            simp [hne]
          · simp [hpj]
        rw [hsum, zero_smul]
      rw [hzero, inner_zero_left, mul_zero]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [inner_smul_right, hx, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [inner_smul_left, hx, mul_zero]

/-- The row subspace $V_i^{\mathfrak{X}}(G) =
\langle C_{\mathfrak{X}}(u \otimes e_{ij}) \mid u \in U, 1 \le j \le m \rangle$. -/
noncomputable def rowSubspace (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  Submodule.span ℂ
    { z | ∃ (w : U) (j : Fin m), z = cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j) }

theorem rowSubspace_def (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    rowSubspace X e i =
      Submodule.span ℂ
        { z | ∃ (w : U) (j : Fin m), z = cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i j) } :=
  rfl

/-- Distinct row subspaces $V_i^{\mathfrak{X}}(G)$ and $V_t^{\mathfrak{X}}(G)$ ($i \neq t$) are
orthogonal. -/
theorem orthogonal_rowSubspace (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) {i t : Fin n} (hit : i ≠ t) :
    rowSubspace X e i ⟂ rowSubspace X e t := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro z hz w hw
  rw [rowSubspace_def] at hz hw
  induction hz using Submodule.span_induction with
  | mem y₁ hy₁ =>
    obtain ⟨u₁, j, rfl⟩ := hy₁
    induction hw using Submodule.span_induction with
    | mem y₂ hy₂ =>
      obtain ⟨u₂, s, rfl⟩ := hy₂
      rw [inner_cartesianSymmetrizer_left X hX V, inner_cartesianSymmetrizer_tmul]
      have hzero :
          generalizedTrace X (Matrix.of fun p q =>
            ⟪stdCartVec e t s q, stdCartVec e i j p⟫_ℂ) u₁ = 0 := by
        simp only [generalizedTrace_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hsum : (∑ p : Fin m, ⟪stdCartVec e t s ((σ : Equiv.Perm (Fin m)) p),
            stdCartVec e i j p⟫_ℂ) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [stdCartVec_apply, stdCartVec_apply]
          by_cases h2 : p = j
          · subst h2
            by_cases h1 : (σ : Equiv.Perm (Fin m)) p = s
            · simp [h1, e.inner_eq_ite, Ne.symm hit]
            · simp [h1]
          · simp [h2]
        rw [hsum, zero_smul]
      rw [hzero, inner_zero_left, mul_zero]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [inner_smul_right, hx, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [inner_smul_left, hx, mul_zero]

/-- Each row subspace is the supremum of its generalized cyclic subspaces:
$V_i^{\mathfrak{X}}(G) = \bigvee_{j=1}^m V_{ij}^{\mathfrak{X}}(G)$. -/
theorem rowSubspace_eq_iSup_cyclicSubspace (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    rowSubspace X e i = ⨆ j : Fin m, cyclicSubspace X e i j := by
  apply le_antisymm
  · rw [rowSubspace_def, Submodule.span_le]
    rintro z ⟨w, j, rfl⟩
    exact le_iSup (fun j => cyclicSubspace X e i j) j
      (cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e w i j)
  · refine iSup_le fun j => ?_
    rw [cyclicSubspace_def, Submodule.span_le]
    rintro z ⟨w, rfl⟩
    exact Submodule.subset_span ⟨w, j, rfl⟩

/-- Decomposition of a row subspace over the active transversal:
$V_i^{\mathfrak{X}}(G) = \bigvee_{j \in \bar{\mathcal{D}}} V_{ij}^{\mathfrak{X}}(G)$. -/
theorem rowSubspace_eq_biSup_active (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (i : Fin n) :
    rowSubspace X e i = ⨆ j ∈ activeOrbitTransversal X D, cyclicSubspace X e i j := by
  rw [rowSubspace_eq_iSup_cyclicSubspace]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    obtain ⟨d, hd, hds⟩ := hD.1 s
    by_cases hdΩ : d ∈ nonvanishingOrbitIndices X
    · rw [cyclicSubspace_eq_of_mem_orbit X e i hds]
      exact le_iSup₂ (f := fun j _ => cyclicSubspace X e i j) d
        ((mem_activeOrbitTransversal X D d).mpr ⟨hd, hdΩ⟩)
    · have hsΩ : s ∉ nonvanishingOrbitIndices X := by
        rwa [← mem_nonvanishingOrbitIndices_of_mem_orbit X hds]
      rw [cyclicSubspace_eq_bot_of_not_mem X hX e i hsΩ]
      exact bot_le
  · refine iSup₂_le fun d _ => le_iSup (fun j => cyclicSubspace X e i j) d

/-- Direct-sum independence of the row subspaces $V_i^{\mathfrak{X}}(G)$. -/
theorem iSupIndep_rowSubspace (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (e : OrthonormalBasis (Fin n) ℂ V) :
    iSupIndep (rowSubspace X e) := by
  rw [iSupIndep_def]
  intro i
  refine Submodule.IsOrtho.disjoint ?_
  rw [Submodule.isOrtho_iSup_right]
  intro t
  rw [Submodule.isOrtho_iSup_right]
  intro hti
  exact orthogonal_rowSubspace X hX e hti.symm

/-- Direct-sum independence of the cyclic subspaces $V_{ij}^{\mathfrak{X}}(G)$ indexed by
$j \in \bar{\mathcal{D}}$. -/
theorem iSupIndep_cyclicSubspace_active (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (i : Fin n) :
    iSupIndep (fun j : activeOrbitTransversal X D => cyclicSubspace X e i j.1) := by
  rw [iSupIndep_def]
  intro j
  refine Submodule.IsOrtho.disjoint ?_
  rw [Submodule.isOrtho_iSup_right]
  intro s
  rw [Submodule.isOrtho_iSup_right]
  intro hsj
  have hhorb : s.1 ∉ MulAction.orbit G j.1 := fun horb =>
    hsj (Subtype.ext (hD.2 s.1 ((mem_activeOrbitTransversal X D s.1).mp s.2).1
      j.1 ((mem_activeOrbitTransversal X D j.1).mp j.2).1 horb))
  exact orthogonal_cyclicSubspace_of_not_mem_orbit X hX e i hhorb

/-- Direct-sum independence of the doubly-indexed family $V_{ij}^{\mathfrak{X}}(G)$ over
$1 \le i \le n$ and $j \in \bar{\mathcal{D}}$. -/
theorem iSupIndep_cyclicSubspace_prod (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    iSupIndep (fun p : Fin n × activeOrbitTransversal X D =>
      cyclicSubspace X e p.1 p.2.1) := by
  rw [iSupIndep_def]
  rintro ⟨i, j⟩
  refine Submodule.IsOrtho.disjoint ?_
  rw [Submodule.isOrtho_iSup_right]
  rintro ⟨i', j'⟩
  rw [Submodule.isOrtho_iSup_right]
  intro hne
  by_cases hi : i = i'
  · subst hi
    have hj : j' ≠ j := fun h => hne (Prod.ext rfl h)
    have hhorb : j'.1 ∉ MulAction.orbit G j.1 := fun horb =>
      hj (Subtype.ext (hD.2 j'.1 ((mem_activeOrbitTransversal X D j'.1).mp j'.2).1
        j.1 ((mem_activeOrbitTransversal X D j.1).mp j.2).1 horb))
    exact orthogonal_cyclicSubspace_of_not_mem_orbit X hX e i hhorb
  · have hsub := orthogonal_rowSubspace X hX e hi
    have hle1 : cyclicSubspace X e i j.1 ≤ rowSubspace X e i := by
      rw [rowSubspace_eq_iSup_cyclicSubspace]
      exact le_iSup (fun s => cyclicSubspace X e i s) j.1
    have hle2 : cyclicSubspace X e i' j'.1 ≤ rowSubspace X e i' := by
      rw [rowSubspace_eq_iSup_cyclicSubspace]
      exact le_iSup (fun s => cyclicSubspace X e i' s) j'.1
    exact (hsub.mono_left hle1).mono_right hle2

/-- Orthogonal direct-sum decomposition of $V^{\mathfrak{X}}(G)$ into row subspaces:
$V^{\mathfrak{X}}(G) = \bigoplus_{i=1}^n V_i^{\mathfrak{X}}(G)$. -/
theorem iSup_rowSubspace_eq_symmClass [FiniteDimensional ℂ U] (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) :
    (⨆ i : Fin n, rowSubspace X e i) = symmClass X V := by
  let u : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U := stdOrthonormalBasis ℂ U
  rw [symmClass_eq_span_stdCartVec X u e]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [rowSubspace_def, Submodule.span_le]
    rintro z ⟨w, j, rfl⟩
    have hw : w = ∑ k : Fin (Module.finrank ℂ U), ⟪u k, w⟫_ℂ • u k := (u.sum_repr' w).symm
    rw [hw, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro z ⟨⟨k, i, j⟩, rfl⟩
    exact le_iSup (fun i => rowSubspace X e i) i
      (Submodule.subset_span ⟨u k, j, rfl⟩)

/-- Orthogonal direct-sum decomposition of $V^{\mathfrak{X}}(G)$ into cyclic subspaces
$\bigoplus_{i=1}^n \bigoplus_{j \in \bar{\mathcal{D}}} V_{ij}^{\mathfrak{X}}(G)$. -/
theorem biSup_cyclicSubspace_eq_symmClass [FiniteDimensional ℂ U] (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    (⨆ i : Fin n, ⨆ j ∈ activeOrbitTransversal X D, cyclicSubspace X e i j) = symmClass X V := by
  simp_rw [← rowSubspace_eq_biSup_active X hX e hD]
  exact iSup_rowSubspace_eq_symmClass X e

end OrbitDecomposition

end Papers.arxiv_2304_11917
