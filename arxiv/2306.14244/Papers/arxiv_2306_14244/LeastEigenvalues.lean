module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_14244.LeastLinear

/-!
# Least Eigenvectors of Odd-Bipartite Uniform Hypergraphs

Formalizes Theorem 5.5 (`\label{odd}`) and the concrete even-order (`k = 4`) non-vacuity and
equality witness `singleEdgeFin4` from Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least
H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- **Odd-bipartite spectral symmetry**:
  `hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite`.
- **Theorem 5.5 (`\label{odd}`)**: `maxLeastEigenvectorCoord_ge_of_isOddBipartite`,
  `maxLeastEigenvectorCoord_eq_iff_isRegular_of_isOddBipartite`.
- **Even-order (`k = 4`) non-vacuity & equality witness**: `singleEdgeFin4`,
  `singleEdgeFin4_witnesses`.

## Source correspondence

- `main.tex` lines 1471–1517 (note the minor typographical slip `\widetilde{x}_i = x_i` on line
  1490 for `\widetilde{x}_i = |x_i|`, immediately clarified on line 1496).
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

variable {k : ℕ} {V : Type*}

private lemma rpow_natCast_inv_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ m) ^ (1 / (m : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]
private lemma rpow_inv_natCast_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 / (m : ℝ))) ^ m = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]

/-! ### Section 6: Theorem 5.5 (`\label{odd}`) and Concrete Even-Order Non-Vacuity Witness -/

/-- For an even-order odd-bipartite `k`-uniform hypergraph `G` (`2 ≤ k`, `[Nonempty V]`),
`λ(G) = -ρ(G)`. -/
theorem hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite [Fintype V]
    [DecidableEq V] [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hOdd : IsOddBipartite G) :
    hypergraphMinHEigenvalue G = -hypergraphSpectralRadius G := by
  rcases (isOddBipartite_iff G).mp hOdd with ⟨V₁, _, _, _, hodd_inter⟩
  obtain ⟨⟨y, hy_sph, hy_eq⟩, _⟩ := isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk
    (isSymmetric_adjTensor G) (isNonneg_adjTensor G)
  rw [maxHEigenvalue_adjTensor hk G] at hy_eq
  let sgn : V → ℝ := fun v ↦ if v ∈ V₁ then -1 else 1; let z : V → ℝ := fun v ↦ sgn v * y v
  have hz_sph : z ∈ lpNormSphere k V := by
    rw [lpNormSphere_eq_lpUnitSphere_of_even hk_even, Hypermatrix.mem_lpUnitSphere_iff]
    have hterm : ∀ v : V, z v ^ k = y v ^ k := fun v ↦ by
      dsimp only [z, sgn]; rw [mul_pow]; split_ifs
      · rw [hk_even.neg_one_pow, one_mul]
      · rw [one_pow, one_mul]
    simp_rw [hterm]; exact (Hypermatrix.mem_unitSphereNonneg.mp hy_sph).2
  have hsgn_edge : ∀ e ∈ G.edges, edgeMonomial sgn e = -1 := fun e he ↦ by
    rw [edgeMonomial_apply, ← Finset.prod_filter_mul_prod_filter_not e (· ∈ V₁),
      Finset.prod_congr rfl fun v hv ↦ show sgn v = -1 by simp [sgn, (Finset.mem_filter.mp hv).2],
      Finset.prod_const, Finset.filter_mem_eq_inter, (hodd_inter e he).1.neg_one_pow,
      Finset.prod_congr rfl fun v hv ↦ show sgn v = 1 by simp [sgn, (Finset.mem_filter.mp hv).2],
      Finset.prod_const, one_pow, mul_one]
  have heval_z : (adjTensor G).eval z = -hypergraphSpectralRadius G := by
    rw [eval_adjTensor_eq (by omega), ← hy_eq, eval_adjTensor_eq (by omega), ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [show edgeMonomial z e = edgeMonomial sgn e * edgeMonomial y e by
      simp [edgeMonomial_apply, z, Finset.prod_mul_distrib], hsgn_edge e he, neg_one_mul]
  refine le_antisymm ?_ ?_
  · exact heval_z ▸
      (hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even hk_even hk G hz_sph).1
  · rw [hypergraphMinHEigenvalue_eq_adjTensor, hypergraphSpectralRadius_eq_adjTensor]
    exact neg_le_of_abs_le ((adjTensor G).abs_le_spectralRadius (by omega)
      (((adjTensor G).isHEigenvalue_iff_isEigenvalue _).mp
        ((adjTensor G).minHEigenvalue_mem_hEigenvalueSet hk_even hk (isSymmetric_adjTensor G))))

private lemma abs_leastEigenvector_is_perron [Fintype V] [DecidableEq V] [Nonempty V]
    (hk_even : Even k) (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hOdd : IsOddBipartite G)
    (hConn : G.toHypergraph.IsConnected) {x : V → ℝ} (hx : IsLeastEigenvector G x) :
    let x' : V → ℝ := fun v ↦ |x v|
    x' ∈ Hypermatrix.unitSphereNonneg k V ∧ x' ∈ Hypermatrix.posOrthant V ∧
      (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x' ∧
      (adjTensor G).eval x' = hypergraphSpectralRadius G := by
  have hlam_eq := hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite hk_even hk hOdd
  rcases (isLeastEigenvector_iff G x).mp hx with ⟨hx_sph, hx_eig⟩
  let x' : V → ℝ := fun v ↦ |x v|
  have hx'_sph : x' ∈ Hypermatrix.unitSphereNonneg k V :=
    mem_unitSphereNonneg_iff_nonneg_and_mem_lpNormSphere.mpr
      ⟨fun _ ↦ abs_nonneg _, by rw [mem_lpNormSphere_iff] at hx_sph ⊢; simpa [x', abs_abs]⟩
  have hcon_le : ∀ u : V, hypergraphSpectralRadius G * x' u ^ (k - 1) ≤
      (adjTensor G).contract x' u := fun u ↦ by
    have hcu := congrFun hx_eig.2 u
    rw [hlam_eq, contract_adjTensor_eq (by omega), Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply] at hcu
    have habs := congrArg abs hcu
    rw [abs_mul, abs_neg, abs_of_nonneg (hypergraphSpectralRadius_nonneg G), abs_pow] at habs
    rw [contract_adjTensor_eq (by omega)]
    exact habs.symm.trans_le ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
      fun e _ ↦ by simp [edgeMonomial_apply, x', Finset.abs_prod]))
  have heval_ge : hypergraphSpectralRadius G ≤ (adjTensor G).eval x' := by
    calc hypergraphSpectralRadius G
        = hypergraphSpectralRadius G * ∑ u : V, x' u ^ k := by
            rw [(Hypermatrix.mem_unitSphereNonneg.mp hx'_sph).2, mul_one]
      _ = ∑ u : V, x' u * (hypergraphSpectralRadius G * x' u ^ (k - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [show x' u ^ k = x' u ^ (k - 1) * x' u by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
      _ ≤ ∑ u : V, x' u * (adjTensor G).contract x' u :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hcon_le u) (abs_nonneg _)
      _ = (adjTensor G).eval x' := (Hypermatrix.eval_eq_sum_mul_contract (by omega) _ _).symm
  have heval_eq : (adjTensor G).eval x' = hypergraphSpectralRadius G :=
    le_antisymm (by rw [← maxHEigenvalue_adjTensor hk G]
                    exact (isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk
                      (isSymmetric_adjTensor G) (isNonneg_adjTensor G)).2 ⟨x', hx'_sph, rfl⟩)
      heval_ge
  have hx'_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x' := by
    rw [← maxHEigenvalue_adjTensor hk G] at heval_eq ⊢
    exact isEigenvector_maxHEigenvalue_of_eval_eq hk (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) hx'_sph heval_eq.symm
  have hx'_max : IsMaxOn (adjTensor G).eval (Hypermatrix.unitSphereNonneg k V) x' :=
    (Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector hk (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) hx'_sph).mpr (by rwa [← hypergraphSpectralRadius_eq_adjTensor])
  exact ⟨hx'_sph, Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hk (isNonneg_adjTensor G)
    ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn) hx'_sph hx'_max,
    hx'_eig, heval_eq⟩
private lemma prod_abs_le_pow {s : Finset V} {f : V → ℝ} {c : ℝ} {m : ℕ}
    (hs : #s = m) (hf : ∀ w ∈ s, |f w| ≤ c) : ∏ w ∈ s, |f w| ≤ c ^ m :=
  (show ∏ w ∈ s, |f w| ≤ ∏ _w ∈ s, c by gcongr with w hw; exact hf w hw).trans_eq
    (by rw [Finset.prod_const, hs])

/-- Lower bound `(-λ(G) / (k * m)) ^ (1 / k) ≤ c_max(G)` for any connected odd-bipartite
even-order `k`-uniform hypergraph with `m ≥ 1` edges (`2 ≤ k`). -/
theorem maxLeastEigenvectorCoord_ge_of_isOddBipartite [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V}
    (hOdd : IsOddBipartite G) (hConn : G.toHypergraph.IsConnected) (hm : 1 ≤ #G.edges) :
    (-hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ))) ^ (1 / (k : ℝ)) ≤
      maxLeastEigenvectorCoord G := by
  have : Nonempty V := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #G.edges)
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [G.edge_card e he]; omega); exact ⟨v⟩
  obtain ⟨⟨x, hx, _, _⟩, hcoord_le, hc_pos⟩ :=
    exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
  obtain ⟨_, _, _, heval_eq⟩ := abs_leastEigenvector_is_perron hk_even hk hOdd hConn hx
  have hlam_eq := hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite hk_even hk hOdd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (#G.edges : ℝ) := mul_pos hk_pos (Nat.cast_pos.mpr hm)
  have hbound : -hypergraphMinHEigenvalue G ≤
      (k : ℝ) * (#G.edges : ℝ) * maxLeastEigenvectorCoord G ^ k := by
    calc -hypergraphMinHEigenvalue G
        = (k : ℝ) * ∑ e ∈ G.edges, edgeMonomial (fun v ↦ |x v|) e := by
            rw [hlam_eq, neg_neg, ← heval_eq, eval_adjTensor_eq (by omega)]
      _ ≤ (k : ℝ) * ∑ _e ∈ G.edges, maxLeastEigenvectorCoord G ^ k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ by
              rw [edgeMonomial_apply]
              exact prod_abs_le_pow (G.edge_card e he) fun w _ ↦ hcoord_le x hx w) hk_pos.le
      _ = (k : ℝ) * (#G.edges : ℝ) * maxLeastEigenvectorCoord G ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiv : -hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ)) ≤
      maxLeastEigenvectorCoord G ^ k := (div_le_iff₀ hkm_pos).mpr (by linarith)
  have hnn : 0 ≤ -hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ)) :=
    div_nonneg (by linarith [hypergraphSpectralRadius_nonneg G]) hkm_pos.le
  have hr := Real.rpow_le_rpow hnn hdiv (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rwa [rpow_natCast_inv_cancel hc_pos.le (by omega)] at hr

/-- Equality characterization for the odd-bipartite lower bound on `maxLeastEigenvectorCoord G`:
equality holds if and only if `G` is regular. -/
theorem maxLeastEigenvectorCoord_eq_iff_isRegular_of_isOddBipartite [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V}
    (hOdd : IsOddBipartite G) (hConn : G.toHypergraph.IsConnected) (hm : 1 ≤ #G.edges) :
    maxLeastEigenvectorCoord G =
        (-hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ))) ^ (1 / (k : ℝ)) ↔
      G.toHypergraph.IsRegular := by
  have : Nonempty V := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #G.edges)
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [G.edge_card e he]; omega); exact ⟨v⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (#G.edges : ℝ) := mul_pos hk_pos (Nat.cast_pos.mpr hm)
  have hlam_eq := hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite hk_even hk hOdd
  obtain ⟨⟨x, hx, _, _⟩, hcoord_le, hc_pos⟩ :=
    exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
  obtain ⟨_, hx'_pos, hx'_eig, heval_eq⟩ :=
    abs_leastEigenvector_is_perron hk_even hk hOdd hConn hx
  constructor
  · intro heq
    have hpow_eq : (k : ℝ) * (#G.edges : ℝ) * maxLeastEigenvectorCoord G ^ k =
        hypergraphSpectralRadius G := by
      have h1 : maxLeastEigenvectorCoord G ^ k =
          -hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ)) := by
        rw [heq, rpow_inv_natCast_cancel
          (div_nonneg (by linarith [hypergraphSpectralRadius_nonneg G]) hkm_pos.le) (by omega)]
      rw [h1, mul_div_cancel₀ _ hkm_pos.ne', hlam_eq, neg_neg]
    have hprod_le : ∀ e ∈ G.edges, edgeMonomial (fun v ↦ |x v|) e ≤
        maxLeastEigenvectorCoord G ^ k := fun e he ↦ by
      rw [edgeMonomial_apply]; exact prod_abs_le_pow (G.edge_card e he) fun w _ ↦ hcoord_le x hx w
    have hsum_eq : ∑ e ∈ G.edges, edgeMonomial (fun v ↦ |x v|) e =
        ∑ _e ∈ G.edges, maxLeastEigenvectorCoord G ^ k := mul_left_cancel₀ hk_pos.ne' (by
      rw [← eval_adjTensor_eq (by omega) G, heval_eq, ← hpow_eq, Finset.sum_const, nsmul_eq_mul]
      ring)
    have hprod_eq : ∀ e ∈ G.edges, edgeMonomial (fun v ↦ |x v|) e =
        maxLeastEigenvectorCoord G ^ k := fun e he ↦ by
      by_contra hne_e
      linarith [Finset.sum_lt_sum hprod_le ⟨e, he, lt_of_le_of_ne (hprod_le e he) hne_e⟩]
    have hall_eq : ∀ v : V, |x v| = maxLeastEigenvectorCoord G := fun v ↦ by
      have hex_edge : ∃ e ∈ G.edges, v ∈ e := by
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #G.edges)
        by_cases hve₀ : v ∈ e₀
        · exact ⟨e₀, he₀, hve₀⟩
        · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [G.edge_card e₀ he₀]; omega)
          obtain ⟨eSet, heSet, ⟨a, hae, hav⟩, _⟩ :=
            (G.toHypergraph.isConnected_iff_forall_cut G.toHypergraph_vertexSet).mp hConn {v}
              ⟨v, rfl⟩ (fun h ↦ hve₀ ((Set.mem_singleton_iff.mp (h ▸ Set.mem_univ u₀)) ▸ hu₀))
          rcases (TauCeti.UniformHypergraph.toHypergraph_edgeSet G ▸ heSet) with ⟨e, heG, rfl⟩
          exact ⟨e, heG, (Set.mem_singleton_iff.mp hav) ▸ Finset.mem_coe.mp hae⟩
      obtain ⟨e, heG, hve⟩ := hex_edge; by_contra hne_v
      have hrest_le : ∏ w ∈ e.erase v, |x w| ≤ maxLeastEigenvectorCoord G ^ (k - 1) :=
        prod_abs_le_pow (by rw [Finset.card_erase_of_mem hve, G.edge_card e heG])
          fun w _ ↦ hcoord_le x hx w
      have hprod_lt : edgeMonomial (fun w ↦ |x w|) e < maxLeastEigenvectorCoord G ^ k := by
        rw [edgeMonomial_apply, ← Finset.mul_prod_erase e (fun w ↦ |x w|) hve]
        exact (mul_lt_mul_of_pos_right (lt_of_le_of_ne (hcoord_le x hx v) hne_v)
          (Finset.prod_pos fun w _ ↦ hx'_pos w)).trans_le
          ((mul_le_mul_of_nonneg_left hrest_le hc_pos.le).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]))
      linarith [hprod_eq e heG]
    rw [show (fun v : V ↦ |x v|) = fun _ : V ↦ maxLeastEigenvectorCoord G from funext hall_eq,
      adjTensor_def] at hx'_eig
    exact G.toHypergraph.isRegular_of_isEigenvector_adjTensor_const (by omega)
      G.toHypergraph_vertexSet G.isUniform_toHypergraph hc_pos.ne' hx'_eig
  · rintro ⟨d, hd_reg⟩
    have hρ_eq : hypergraphSpectralRadius G = (d : ℝ) := by
      rw [hypergraphSpectralRadius_def]
      exact hd_reg.spectralRadius_eq (by omega) G.toHypergraph_vertexSet G.isUniform_toHypergraph
    have hhand : (Fintype.card V : ℝ) * (d : ℝ) = (k : ℝ) * (#G.edges : ℝ) := by
      have h := G.isUniform_toHypergraph.sum_degree_eq_mul_size_univ
      simp_rw [(G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
        G.toHypergraph_vertexSet d).mp hd_reg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      rw [← G.toHypergraph.card_edgeFinset, edgeFinset_toHypergraph] at h; exact_mod_cast h
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let u : V → ℝ := Hypermatrix.uniformVec k V
    have hu_eig : (adjTensor G).IsEigenvector (d : ℝ) u := by
      have h1_eig : (adjTensor G).IsEigenvector (d : ℝ) (1 : V → ℝ) :=
        ⟨fun h0 ↦ by simpa using congrFun h0 (Classical.arbitrary V), funext fun v ↦ by
          rw [adjTensor_def, G.toHypergraph.contract_adjTensor_one (by omega)
            G.isUniform_toHypergraph v, (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
            G.toHypergraph_vertexSet d).mp hd_reg v]; simp [Hypermatrix.powVec_apply]⟩
      rw [show u = ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) • (1 : V → ℝ) from
        funext fun _ ↦ by simp [u, Hypermatrix.uniformVec_apply]]
      exact h1_eig.smul (by omega) (Real.rpow_pos_of_pos hcard_pos _).ne'
    have hc_le : maxLeastEigenvectorCoord G ≤ (1 / (Fintype.card V : ℝ)) ^ (1 / (k : ℝ)) := by
      obtain ⟨⟨x₀, hx₀, i₀, hi₀⟩, _, _⟩ :=
        exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
      obtain ⟨hx₀'_sph, hx₀'_pos, hx₀'_eig, _⟩ :=
        abs_leastEigenvector_is_perron hk_even hk hOdd hConn hx₀
      have heq_vec := Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hk
        (isNonneg_adjTensor G) ((isWeaklyIrreducible_adjTensor_iff_isConnected hk G).mpr hConn)
        hx₀'_sph (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))
        hx₀'_pos Hypermatrix.uniformVec_mem_posOrthant hx₀'_eig hu_eig
      have h1 : x₀ i₀ ≤ u i₀ := (le_abs_self (x₀ i₀)).trans_eq (congrFun heq_vec i₀)
      have : u i₀ = (1 / (Fintype.card V : ℝ)) ^ (1 / (k : ℝ)) := by
        simp only [u, Hypermatrix.uniformVec_apply, one_div, Real.inv_rpow hcard_pos.le,
          Real.rpow_neg hcard_pos.le, neg_div]
      linarith
    have hfrac_eq : -hypergraphMinHEigenvalue G / ((k : ℝ) * (#G.edges : ℝ)) =
        1 / (Fintype.card V : ℝ) := by
      rw [hlam_eq, neg_neg, hρ_eq, ← hhand]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        by_contra hle0; push Not at hle0
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
        rw [hd0, Nat.cast_zero, mul_zero] at hhand; linarith
      field_simp [hcard_pos.ne', hd_pos.ne']
    rw [hfrac_eq]
    exact le_antisymm hc_le (hfrac_eq ▸ maxLeastEigenvectorCoord_ge_of_isOddBipartite hk_even hk
      hOdd hConn hm)

/-- Concrete even-order (`k = 4`) single-edge `4`-uniform hypergraph on `Fin 4` witnessing
non-vacuity and simultaneous equality attainment for the linear and odd-bipartite bounds. -/
def singleEdgeFin4 : TauCeti.UniformHypergraph 4 (Fin 4) where
  edges := {Finset.univ}
  edge_card := by decide

lemma singleEdgeFin4_edges_def : singleEdgeFin4.edges = {Finset.univ} := by rfl

/-- `singleEdgeFin4` is linear, connected, `1`-regular, and odd-bipartite, with
`λ(singleEdgeFin4) = -1` and `c_max(singleEdgeFin4) = (1 / 4) ^ (1 / 4)`, witnessing joint
non-vacuity and equality attainment of the linear and odd-bipartite least-eigenvector bounds for
`k = 4 > 2`. -/
theorem singleEdgeFin4_witnesses :
    singleEdgeFin4.IsLinear ∧ singleEdgeFin4.toHypergraph.IsConnected ∧
      singleEdgeFin4.toHypergraph.IsRegular ∧ IsOddBipartite singleEdgeFin4 ∧
      hypergraphMinHEigenvalue singleEdgeFin4 = -1 ∧
      maxLeastEigenvectorCoord singleEdgeFin4 = (1 / (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  have hLin : singleEdgeFin4.IsLinear :=
    TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one.mpr fun e₁ he₁ e₂ he₂ hne ↦ by
      rw [singleEdgeFin4_edges_def, Finset.mem_singleton] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  have hConn : singleEdgeFin4.toHypergraph.IsConnected :=
    (singleEdgeFin4.toHypergraph.isConnected_iff_forall_cut
      singleEdgeFin4.toHypergraph_vertexSet).mpr fun I ⟨a, ha⟩ hI_ne ↦ by
        obtain ⟨b, hb⟩ : ∃ b : Fin 4, b ∉ I := by
          by_contra hall; push Not at hall; exact hI_ne (Set.eq_univ_of_forall hall)
        exact ⟨(Finset.univ : Finset (Fin 4)), by
          rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet, singleEdgeFin4_edges_def]
          exact Finset.mem_singleton_self _, ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩
  have hReg : singleEdgeFin4.toHypergraph.IsRegular :=
    ⟨1, (singleEdgeFin4.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
      singleEdgeFin4.toHypergraph_vertexSet 1).mpr fun v ↦ by
        rw [← singleEdgeFin4.toHypergraph.card_incEdgeFinset v, incEdgeFinset_toHypergraph,
          show singleEdgeFin4.incEdges v = {Finset.univ} by
            ext e; simp only [TauCeti.UniformHypergraph.mem_incEdges_iff, singleEdgeFin4_edges_def,
              Finset.mem_singleton]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Finset.mem_univ v⟩⟩,
          Finset.card_singleton]⟩
  have hOdd : IsOddBipartite singleEdgeFin4 :=
    (isOddBipartite_iff _).mpr ⟨{0}, {1, 2, 3}, by decide, by decide, fun e he ↦ by
      rw [singleEdgeFin4_edges_def, Finset.mem_singleton] at he; subst he
      exact ⟨by decide, by decide⟩⟩
  have hcard : #singleEdgeFin4.edges = 1 := by rw [singleEdgeFin4_edges_def, Finset.card_singleton]
  have hlam : hypergraphMinHEigenvalue singleEdgeFin4 = -1 :=
    hypergraphMinHEigenvalue_eq_neg_one_of_card_edges_eq_one (by decide) (by decide) hcard
  have hcmax : maxLeastEigenvectorCoord singleEdgeFin4 = (1 / (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
    have heq := (maxLeastEigenvectorCoord_eq_iff_isRegular_of_isOddBipartite (by decide)
      (by decide) hOdd hConn (by omega)).mpr hReg
    rw [hlam, hcard] at heq; simpa using heq
  exact ⟨hLin, hConn, hReg, hOdd, hlam, hcmax⟩

end Papers.arxiv_2306_14244
