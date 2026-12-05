module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.LowRankCovering
public import Papers.arxiv_2312_02088.Defs

/-!
# Finite Projector Embeddings for Conditioned Rank-Two Tensor Subspaces

This module formalizes Section 4 Lemma 4.5 (`\label{lemma:embedding}`, *Finite projector
embeddings*) of `arXiv:2312.02088v2` and its intermediate grid-covering, Kronecker product
perturbation, second singular value, and orthogonal projector perturbation bounds inside
`namespace Papers.arxiv_2312_02088`:

* Finite $\tau$-nets on the unit sphere in $\mathbb{R}^m$ of cardinality at most $(6 / \tau)^m$
  and their $2 d$-fold products covering pairs of unit mode-factor families
  (`exists_unitSphere_finset_net`, `exists_unitModeFactors_finset_net`,
  `exists_unitModeFactorPair_finset_net`, `\label{eq:grideps}`).
* Telescoping Kronecker product perturbation bounds for unit mode-factor families
  (`norm_iteratedKroneckerVec_sub_le_mul`, `norm_iteratedKroneckerVec_sub_le`,
  `one_add_div_sq_pow_sub_one_le`, `norm_iteratedKroneckerVec_sub_le_two_mul_div`,
  `\label{eq:gridbound}`), the Frobenius residual bound for $\Delta_b = \tilde{W} - W_j$
  (`frobenius_norm_kroneckerFactorMatrix_sub_le`), and the repaired Gram residual bound for
  $\Delta_c = \tilde{W}^T \tilde{W} - W_j^T W_j$
  (`frobenius_norm_gram_kroneckerFactorMatrix_sub_le`).
* Exact Frobenius norm and singular value identities for two-column Kronecker factor matrices
  (`frobenius_norm_sq_kroneckerFactorMatrix`, `singularValue_zero_sq_add_singularValue_one_sq`,
  `inv_singularValue_one_sq_kroneckerFactorMatrix`,
  `inv_singularValue_one_sq_kroneckerFactorMatrix_le`,
  `one_div_le_singularValue_one_kroneckerFactorMatrix`) and rank-two orthogonal projector
  perturbation bounds (`singularValue_one_pos_of_frobenius_norm_sub_lt`,
  `sq_frobenius_norm_proj_sub_eq_two_mul_sq_one_sub_proj_mul`,
  `one_sub_proj_mul_eq_one_sub_proj_mul_sub_mul_inv`,
  `frobenius_norm_proj_sub_le_sqrt_two_mul_div_singularValue_one`).
* Nonemptiness of $\mathcal{Q}_{2,\Omega}$ (`q2Omega_nonempty`) and Lemma 4.5
  (`exists_finite_projector_embedding_twenty_four`, `exists_finite_projector_embedding`,
  `\label{lemma:embedding}`, `\label{eq:projdiff}`).

## Main declarations

* `Papers.arxiv_2312_02088.exists_unitSphere_finset_net`,
  `Papers.arxiv_2312_02088.exists_unitModeFactors_finset_net`,
  `Papers.arxiv_2312_02088.exists_unitModeFactorPair_finset_net`:
  finite $\tau$-nets on one and $2 d$ unit spheres (`\label{eq:grideps}`).
* `Papers.arxiv_2312_02088.norm_iteratedKroneckerVec_sub_le`,
  `Papers.arxiv_2312_02088.one_add_div_sq_pow_sub_one_le`,
  `Papers.arxiv_2312_02088.frobenius_norm_kroneckerFactorMatrix_sub_le`,
  `Papers.arxiv_2312_02088.frobenius_norm_gram_kroneckerFactorMatrix_sub_le`:
  Kronecker vector, factor matrix, and repaired Gram perturbation bounds (`\label{eq:gridbound}`).
* `Papers.arxiv_2312_02088.inv_singularValue_one_sq_kroneckerFactorMatrix`,
  `Papers.arxiv_2312_02088.one_sub_proj_mul_eq_one_sub_proj_mul_sub_mul_inv`,
  `Papers.arxiv_2312_02088.frobenius_norm_proj_sub_le_sqrt_two_mul_div_singularValue_one`:
  second singular value formula and rank-two orthogonal projector perturbation bound.
* `Papers.arxiv_2312_02088.q2Omega_nonempty`,
  `Papers.arxiv_2312_02088.exists_finite_projector_embedding_twenty_four`,
  `Papers.arxiv_2312_02088.exists_finite_projector_embedding`:
  nonemptiness of $\mathcal{Q}_{2,\Omega}$ and Lemma 4.5 (`\label{lemma:embedding}`).

## Source correspondence

* `article.tex`, Section 4 (`\label{lemma:embedding}`,
  `\label{eq:projdiff}`, `\label{eq:grideps}`, `\label{eq:gridbound}`, lines 478–556).

## Formalization notes

* Section 4, proof of Lemma 4.5 (`article.tex:512-515, 534-545`): the intermediate bound
  $\|\Delta_c\|_F \le 8 \zeta / \Omega^2$ is false under Lemma 4.5's hypotheses (disproved in
  `Papers.arxiv_2312_02088.Errata`, `gram_residual_paper_bound_counterexample`); the valid
  bound is $\|\Delta_c\|_F \le 8 \zeta / \Omega$
  (`frobenius_norm_gram_kroneckerFactorMatrix_sub_le`). Lemma 4.5 itself holds and is proved here
  directly via `frobenius_norm_proj_sub_le_sqrt_two_mul_div_singularValue_one`. See
  `Papers/arxiv_2312_02088/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2312_02088

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Finite $\tau$-Grids on the Unit Sphere and $2 d$ Unit Spheres (`\label{eq:grideps}`) -/

section UnitSphereGrids

private theorem norm_toLp_sq_eq_dotProduct {N : ℕ} (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private theorem norm_toLp_eq_one_iff_dotProduct {N : ℕ} (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 v‖ = 1 ↔ dotProduct v v = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_toLp_sq_eq_dotProduct]

/-- For every dimension $m \ge 1$ and accuracy $0 < \tau \le 1$, there exists a nonempty finite
grid $G \subset S^{m-1}$ on the unit sphere in $\mathbb{R}^m$ covering every unit vector within
Euclidean distance $\tau$ (`\label{eq:grideps}`) and satisfying $|G| \le (6 / \tau)^m$
(`article.tex:550`). -/
theorem exists_unitSphere_finset_net (m : ℕ) (hm : 1 ≤ m) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ G : Finset (Fin m → ℝ),
      (∀ v ∈ G, dotProduct v v = 1) ∧
      (∀ u : Fin m → ℝ, dotProduct u u = 1 →
        ∃ v ∈ G, ‖WithLp.toLp 2 (u - v)‖ ≤ τ) ∧
      1 ≤ G.card ∧
      (G.card : ℝ) ≤ (6 / τ) ^ m := by
  classical
  obtain ⟨F, _, hF_cov, hF_card⟩ :=
    Metric.exists_euclidean_closedBall_finset_net m (R := 1) (ε := τ / 2)
      zero_le_one (half_pos hτ0)
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | ‖x‖ = 1}
  have hS_cov : ∀ x ∈ S, ∃ y ∈ F, dist x y ≤ τ / 2 := fun x hx ↦ by
    have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hx]
    obtain ⟨y, hyF, hxy⟩ := hF_cov x hx_ball
    exact ⟨y, hyF, by rwa [dist_eq_norm]⟩
  obtain ⟨𝒩, h𝒩_sub, h𝒩_card, h𝒩_cov⟩ :=
    Metric.exists_internal_finset_net_of_external hS_cov
  let G : Finset (Fin m → ℝ) := 𝒩.image WithLp.ofLp
  have hG_unit : ∀ v ∈ G, dotProduct v v = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx𝒩, rfl⟩
    have hx1 : ‖x‖ = 1 := h𝒩_sub hx𝒩
    exact (norm_toLp_eq_one_iff_dotProduct x.ofLp).mp hx1
  have hG_cov : ∀ u : Fin m → ℝ, dotProduct u u = 1 →
      ∃ v ∈ G, ‖WithLp.toLp 2 (u - v)‖ ≤ τ := by
    intro u hu
    have huS : WithLp.toLp 2 u ∈ S := (norm_toLp_eq_one_iff_dotProduct u).mpr hu
    obtain ⟨y, hy𝒩, hxy⟩ := h𝒩_cov (WithLp.toLp 2 u) huS
    refine ⟨y.ofLp, Finset.mem_image_of_mem WithLp.ofLp hy𝒩, ?_⟩
    change ‖WithLp.toLp 2 u - y‖ ≤ τ
    rwa [← dist_eq_norm]
  have hG_pos : 1 ≤ G.card := by
    let u₀ : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
    have hu₀ : dotProduct u₀ u₀ = 1 := by simp [u₀]
    obtain ⟨v, hvG, _⟩ := hG_cov u₀ hu₀
    exact Finset.Nonempty.card_pos ⟨v, hvG⟩
  have hG_card : (G.card : ℝ) ≤ (6 / τ) ^ m := by
    have h6 : 1 + 2 * (1 : ℝ) / (τ / 2) ≤ 6 / τ := by
      have h1 : 1 ≤ 1 / τ := (one_le_div hτ0).mpr hτ1
      have h2 : 1 + 2 * (1 : ℝ) / (τ / 2) = 1 + 4 / τ := by field_simp; ring
      linarith [show 4 / τ + 1 / τ = 5 / τ by ring,
        show 5 / τ ≤ 6 / τ by exact div_le_div_of_nonneg_right (by norm_num) hτ0.le]
    calc (G.card : ℝ)
        ≤ (𝒩.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (F.card : ℝ) := by exact_mod_cast h𝒩_card
      _ ≤ (1 + 2 * 1 / (τ / 2)) ^ m := hF_card
      _ ≤ (6 / τ) ^ m := pow_le_pow_left₀ (by positivity) h6 m
  exact ⟨G, hG_unit, hG_cov, hG_pos, hG_card⟩

/-- Lifting `exists_unitSphere_finset_net` to $d$ unit spheres (`article.tex:489-493, 550`):
for $m \ge 1$ and $0 < \tau \le 1$, there exists a nonempty finite grid of unit mode-factor
families `w : Fin d → Fin m → ℝ` of cardinality at most $(6 / \tau)^{m d}$ covering every
`IsUnitModeFactors` family mode-wise within $\tau$ in $\ell_2$ norm. -/
theorem exists_unitModeFactors_finset_net (d m : ℕ) (hm : 1 ≤ m) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ G_d : Finset (Fin d → Fin m → ℝ),
      (∀ w ∈ G_d, IsUnitModeFactors (m := fun _ : Fin d ↦ m) w) ∧
      (∀ wt : Fin d → Fin m → ℝ, IsUnitModeFactors (m := fun _ : Fin d ↦ m) wt →
        ∃ w ∈ G_d, ∀ s : Fin d, ‖WithLp.toLp 2 (wt s - w s)‖ ≤ τ) ∧
      1 ≤ G_d.card ∧
      (G_d.card : ℝ) ≤ (6 / τ) ^ (m * d) := by
  classical
  obtain ⟨G, hG_unit, hG_cov, hG_pos, hG_card⟩ :=
    exists_unitSphere_finset_net m hm hτ0 hτ1
  let G_d : Finset (Fin d → Fin m → ℝ) := Fintype.piFinset fun _ : Fin d ↦ G
  refine ⟨G_d, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [isUnitModeFactors_iff]
    exact fun s ↦ hG_unit (w s) ((Fintype.mem_piFinset.mp hw) s)
  · intro wt hwt
    have hex : ∀ s : Fin d, ∃ v ∈ G, ‖WithLp.toLp 2 (wt s - v)‖ ≤ τ :=
      fun s ↦ hG_cov (wt s) (hwt.dotProduct_self s)
    refine ⟨fun s ↦ (hex s).choose,
      Fintype.mem_piFinset.mpr fun s ↦ (hex s).choose_spec.1,
      fun s ↦ (hex s).choose_spec.2⟩
  · rw [show G_d.card = G.card ^ d by
      simp [G_d, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]]
    exact Nat.one_le_pow d G.card hG_pos
  · calc (G_d.card : ℝ)
        = (G.card : ℝ) ^ d := by
          simp [G_d, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
      _ ≤ ((6 / τ) ^ m) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hG_card d
      _ = (6 / τ) ^ (m * d) := (pow_mul (6 / τ) m d).symm

/-- Lifting `exists_unitModeFactors_finset_net` to $2 d$ unit spheres (`\label{eq:grideps}`,
`article.tex:489-497, 550-553`): for $m \ge 1$ and $0 < \tau \le 1$, there exists a nonempty
finite grid of pairs `(w₁, w₂)` of unit mode-factor families of cardinality at most
$(6 / \tau)^{2 m d}$ approximating every pair `(wt₁, wt₂)` of unit mode-factor families mode-wise
within $\tau$ in $\ell_2$ norm. -/
theorem exists_unitModeFactorPair_finset_net (d m : ℕ) (hm : 1 ≤ m) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ G_pair : Finset ((Fin d → Fin m → ℝ) × (Fin d → Fin m → ℝ)),
      (∀ p ∈ G_pair,
        IsUnitModeFactors (m := fun _ : Fin d ↦ m) p.1 ∧
        IsUnitModeFactors (m := fun _ : Fin d ↦ m) p.2) ∧
      (∀ wt₁ wt₂ : Fin d → Fin m → ℝ,
        IsUnitModeFactors (m := fun _ : Fin d ↦ m) wt₁ →
        IsUnitModeFactors (m := fun _ : Fin d ↦ m) wt₂ →
        ∃ p ∈ G_pair,
          (∀ s : Fin d, ‖WithLp.toLp 2 (wt₁ s - p.1 s)‖ ≤ τ) ∧
          (∀ s : Fin d, ‖WithLp.toLp 2 (wt₂ s - p.2 s)‖ ≤ τ)) ∧
      1 ≤ G_pair.card ∧
      (G_pair.card : ℝ) ≤ (6 / τ) ^ (2 * m * d) := by
  obtain ⟨G_d, hGd_unit, hGd_cov, hGd_pos, hGd_card⟩ :=
    exists_unitModeFactors_finset_net d m hm hτ0 hτ1
  refine ⟨G_d ×ˢ G_d, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact ⟨hGd_unit p.1 hp1, hGd_unit p.2 hp2⟩
  · intro wt₁ wt₂ hwt₁ hwt₂
    obtain ⟨w₁, hw₁, h1⟩ := hGd_cov wt₁ hwt₁
    obtain ⟨w₂, hw₂, h2⟩ := hGd_cov wt₂ hwt₂
    exact ⟨(w₁, w₂), Finset.mem_product.mpr ⟨hw₁, hw₂⟩, h1, h2⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hGd_pos hGd_pos
  · calc ((G_d ×ˢ G_d).card : ℝ)
        = (G_d.card : ℝ) * (G_d.card : ℝ) := by
          simp only [Finset.card_product, Nat.cast_mul]
      _ ≤ (6 / τ) ^ (m * d) * (6 / τ) ^ (m * d) :=
          mul_le_mul hGd_card hGd_card (Nat.cast_nonneg _) (by positivity)
      _ = (6 / τ) ^ (2 * m * d) := by
          rw [← pow_add]; congr 1; ring

end UnitSphereGrids

/-! ### 2. Kronecker Product Perturbation Bound (`\label{eq:gridbound}`, `article.tex:499-515`) -/

section KroneckerPerturbation

private theorem norm_toLp_vecKronecker {M L : ℕ} (a : Fin M → ℝ) (b : Fin L → ℝ) :
    ‖WithLp.toLp 2 (vecKronecker a b)‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct,
    norm_toLp_sq_eq_dotProduct, dotProduct_vecKronecker]

private theorem vecKronecker_sub_vecKronecker {M L : ℕ}
    (a₁ a₂ : Fin M → ℝ) (b₁ b₂ : Fin L → ℝ) :
    vecKronecker a₁ b₁ - vecKronecker a₂ b₂ =
      vecKronecker (a₁ - a₂) b₁ + vecKronecker a₂ (b₁ - b₂) := by
  ext p
  simp only [Pi.sub_apply, Pi.add_apply, vecKronecker_apply]
  ring

private theorem norm_toLp_comp_finCast {A B : ℕ} (h : A = B) (v : Fin B → ℝ) :
    ‖WithLp.toLp 2 (fun p : Fin A ↦ v (Fin.cast h p))‖ = ‖WithLp.toLp 2 v‖ := by
  subst h
  rfl

/-- Telescoping linear Kronecker product perturbation bound: if `wt` and `w` are unit mode-factor
families with mode-wise $\ell_2$ distance at most $\tau$, then
$\|\bigotimes_{s=1}^d \tilde{w}^{(s)} - \bigotimes_{s=1}^d w^{(s)}\|_2 \le d \tau$. -/
theorem norm_iteratedKroneckerVec_sub_le_mul {d : ℕ} {m : Fin d → ℕ}
    {wt w : (s : Fin d) → Fin (m s) → ℝ}
    (hwt : IsUnitModeFactors wt) (hw : IsUnitModeFactors w) {τ : ℝ}
    (happrox : ∀ s : Fin d, ‖WithLp.toLp 2 (wt s - w s)‖ ≤ τ) :
    ‖WithLp.toLp 2 (iteratedKroneckerVec wt - iteratedKroneckerVec w)‖ ≤ (d : ℝ) * τ := by
  induction d with
  | zero =>
    have hzero : iteratedKroneckerVec wt - iteratedKroneckerVec w = 0 := by
      ext p; simp
    simp [hzero]
  | succ d ih =>
    let wt' : (k : Fin d) → Fin (m k.castSucc) → ℝ := fun k ↦ wt k.castSucc
    let w' : (k : Fin d) → Fin (m k.castSucc) → ℝ := fun k ↦ w k.castSucc
    have hwt' : IsUnitModeFactors wt' :=
      isUnitModeFactors_iff.mpr fun k ↦ hwt.dotProduct_self k.castSucc
    have hw' : IsUnitModeFactors w' :=
      isUnitModeFactors_iff.mpr fun k ↦ hw.dotProduct_self k.castSucc
    have happrox' : ∀ k : Fin d, ‖WithLp.toLp 2 (wt' k - w' k)‖ ≤ τ :=
      fun k ↦ happrox k.castSucc
    have hih := ih hwt' hw' happrox'
    have hcast_eq :
        iteratedKroneckerVec wt - iteratedKroneckerVec w =
          fun p ↦ (vecKronecker (wt (Fin.last d)) (iteratedKroneckerVec wt') -
            vecKronecker (w (Fin.last d)) (iteratedKroneckerVec w'))
            (Fin.cast ((Fin.prod_univ_castSucc m).trans (mul_comm _ _)) p) := by
      ext p; simp [wt', w']
    rw [hcast_eq, norm_toLp_comp_finCast, vecKronecker_sub_vecKronecker]
    have htri :
        ‖WithLp.toLp 2 (vecKronecker (wt (Fin.last d) - w (Fin.last d)) (iteratedKroneckerVec wt') +
          vecKronecker (w (Fin.last d)) (iteratedKroneckerVec wt' - iteratedKroneckerVec w'))‖ ≤
        ‖WithLp.toLp 2 (vecKronecker (wt (Fin.last d) - w (Fin.last d))
          (iteratedKroneckerVec wt'))‖ +
        ‖WithLp.toLp 2 (vecKronecker (w (Fin.last d))
          (iteratedKroneckerVec wt' - iteratedKroneckerVec w'))‖ :=
      norm_add_le _ _
    have hnorm_b₁ : ‖WithLp.toLp 2 (iteratedKroneckerVec wt')‖ = 1 :=
      (norm_toLp_eq_one_iff_dotProduct _).mpr hwt'.dotProduct_iteratedKroneckerVec_self
    have hnorm_a₂ : ‖WithLp.toLp 2 (w (Fin.last d))‖ = 1 :=
      (norm_toLp_eq_one_iff_dotProduct _).mpr (hw.dotProduct_self (Fin.last d))
    rw [norm_toLp_vecKronecker, norm_toLp_vecKronecker, hnorm_b₁, hnorm_a₂, mul_one,
      one_mul] at htri
    push_cast
    linarith [happrox (Fin.last d)]

/-- Elementary Bernoulli inequality: $d \tau \le (1 + \tau)^d - 1$ for all $d \in \mathbb{N}$
and $\tau \ge 0$. -/
theorem mul_le_one_add_pow_sub_one (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (d : ℝ) * τ ≤ (1 + τ) ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 1 ≤ (1 + τ) ^ d := one_le_pow₀ (by linarith)
    have hmul : τ ≤ τ * (1 + τ) ^ d := le_mul_of_one_le_right hτ hpow
    push_cast
    calc ((d : ℝ) + 1) * τ = (d : ℝ) * τ + τ := by ring
      _ ≤ ((1 + τ) ^ d - 1) + τ * (1 + τ) ^ d := add_le_add ih hmul
      _ = (1 + τ) ^ (d + 1) - 1 := by rw [pow_succ]; ring

/-- Telescoping Kronecker product perturbation bound (`article.tex:506`): if `wt` and `w` are unit
mode-factor families with mode-wise $\ell_2$ distance at most $\tau \ge 0$, then
$\|\bigotimes_{s=1}^d \tilde{w}^{(s)} - \bigotimes_{s=1}^d w^{(s)}\|_2 \le (1 + \tau)^d - 1$. -/
theorem norm_iteratedKroneckerVec_sub_le {d : ℕ} {m : Fin d → ℕ}
    {wt w : (s : Fin d) → Fin (m s) → ℝ}
    (hwt : IsUnitModeFactors wt) (hw : IsUnitModeFactors w) {τ : ℝ} (hτ : 0 ≤ τ)
    (happrox : ∀ s : Fin d, ‖WithLp.toLp 2 (wt s - w s)‖ ≤ τ) :
    ‖WithLp.toLp 2 (iteratedKroneckerVec wt - iteratedKroneckerVec w)‖ ≤ (1 + τ) ^ d - 1 :=
  (norm_iteratedKroneckerVec_sub_le_mul hwt hw happrox).trans (mul_le_one_add_pow_sub_one d hτ)

private theorem one_add_pow_sub_one_le_two_mul (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hku : (k : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ k - 1 ≤ 2 * (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hku ⊢
    have hku' : (k : ℝ) * u ≤ 1 / 2 := by linarith
    have hih := ih hku'
    have hpow_le : (1 + u) ^ k ≤ 2 := by linarith
    calc (1 + u) ^ (k + 1) - 1
        = ((1 + u) ^ k - 1) + u * (1 + u) ^ k := by rw [pow_succ]; ring
      _ ≤ 2 * (k : ℝ) * u + u * 2 :=
          add_le_add hih (mul_le_mul_of_nonneg_left hpow_le hu0)
      _ = 2 * ((k : ℝ) + 1) * u := by ring

/-- Binomial/geometric bound (`\label{eq:gridbound}`, `article.tex:507-508`): for
$\Omega \ge d \ge 2$ and $0 \le \zeta \le 1$,
$(1 + \zeta / \Omega^2)^d - 1 \le 2 (\zeta / \Omega)$. -/
theorem one_add_div_sq_pow_sub_one_le {d : ℕ} (hd : 2 ≤ d) {Ω ζ : ℝ}
    (hΩ : (d : ℝ) ≤ Ω) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (1 + ζ / Ω ^ 2) ^ d - 1 ≤ 2 * (ζ / Ω) := by
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hΩ_ge_two : 2 ≤ Ω := hd_ge_two.trans hΩ
  have hΩ_pos : 0 < Ω := by linarith
  have hdu_le : (d : ℝ) * (ζ / Ω ^ 2) ≤ ζ / Ω := by
    calc (d : ℝ) * (ζ / Ω ^ 2)
        ≤ Ω * (ζ / Ω ^ 2) := mul_le_mul_of_nonneg_right hΩ (by positivity)
      _ = ζ / Ω := by field_simp [hΩ_pos.ne']
  have hζΩ_le : ζ / Ω ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hΩ_pos zero_lt_two]
    linarith
  calc (1 + ζ / Ω ^ 2) ^ d - 1
      ≤ 2 * (d : ℝ) * (ζ / Ω ^ 2) :=
        one_add_pow_sub_one_le_two_mul d (by positivity) (hdu_le.trans hζΩ_le)
    _ = 2 * ((d : ℝ) * (ζ / Ω ^ 2)) := by ring
    _ ≤ 2 * (ζ / Ω) := mul_le_mul_of_nonneg_left hdu_le zero_le_two

/-- Kronecker vector perturbation bound (`\label{eq:gridbound}`, `article.tex:506-509`): for
$\Omega \ge d \ge 2$, $0 \le \zeta \le 1$, and mode-wise accuracy $\tau = \zeta / \Omega^2$,
$\|\tilde{w} - w\|_2 \le 2 (\zeta / \Omega)$. -/
theorem norm_iteratedKroneckerVec_sub_le_two_mul_div {d : ℕ} (hd : 2 ≤ d) {m : Fin d → ℕ}
    {wt w : (s : Fin d) → Fin (m s) → ℝ}
    (hwt : IsUnitModeFactors wt) (hw : IsUnitModeFactors w) {Ω ζ : ℝ}
    (hΩ : (d : ℝ) ≤ Ω) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (happrox : ∀ s : Fin d, ‖WithLp.toLp 2 (wt s - w s)‖ ≤ ζ / Ω ^ 2) :
    ‖WithLp.toLp 2 (iteratedKroneckerVec wt - iteratedKroneckerVec w)‖ ≤ 2 * (ζ / Ω) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le hd_pos hΩ
  exact (norm_iteratedKroneckerVec_sub_le hwt hw (by positivity) happrox).trans
    (one_add_div_sq_pow_sub_one_le hd hΩ hζ0 hζ1)

private theorem frobenius_norm_sq_eq_sum_sq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin M, ∑ j : Fin N, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Squared Frobenius norm of the difference of two-column Kronecker factor matrices equals the
sum of the squared Euclidean norms of their two column differences. -/
theorem sq_frobenius_norm_kroneckerFactorMatrix_sub {d : ℕ} {m : Fin d → ℕ}
    (wt₁ wt₂ w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    ‖kroneckerFactorMatrix wt₁ wt₂ - kroneckerFactorMatrix w₁ w₂‖ ^ 2 =
      ‖WithLp.toLp 2 (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)‖ ^ 2 +
      ‖WithLp.toLp 2 (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  congr 1 <;>
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]

/-- If both columns of $\tilde{W} - W_j$ have $\ell_2$ norm at most $B \ge 0$, then
$\|\tilde{W} - W_j\|_F \le \sqrt{2} B$. -/
theorem frobenius_norm_kroneckerFactorMatrix_sub_le_sqrt_two_mul {d : ℕ} {m : Fin d → ℕ}
    {wt₁ wt₂ w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h₁ : ‖WithLp.toLp 2 (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)‖ ≤ B)
    (h₂ : ‖WithLp.toLp 2 (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂)‖ ≤ B) :
    ‖kroneckerFactorMatrix wt₁ wt₂ - kroneckerFactorMatrix w₁ w₂‖ ≤ Real.sqrt 2 * B := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [sq_frobenius_norm_kroneckerFactorMatrix_sub, mul_pow, Real.sq_sqrt zero_le_two]
  have h1sq := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h2sq := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  linarith

/-- Frobenius residual bound for $\Delta_b := \tilde{W} - W_j$ (`article.tex:510`): for
$\Omega \ge d \ge 2$, $0 \le \zeta \le 1$, and mode-wise accuracy $\tau = \zeta / \Omega^2$,
$\|\tilde{W} - W_j\|_F \le 2 \sqrt{2} (\zeta / \Omega)$. -/
theorem frobenius_norm_kroneckerFactorMatrix_sub_le {d : ℕ} (hd : 2 ≤ d) {m : Fin d → ℕ}
    {wt₁ wt₂ w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hwt₁ : IsUnitModeFactors wt₁) (hwt₂ : IsUnitModeFactors wt₂)
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    {Ω ζ : ℝ} (hΩ : (d : ℝ) ≤ Ω) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (happrox₁ : ∀ s : Fin d, ‖WithLp.toLp 2 (wt₁ s - w₁ s)‖ ≤ ζ / Ω ^ 2)
    (happrox₂ : ∀ s : Fin d, ‖WithLp.toLp 2 (wt₂ s - w₂ s)‖ ≤ ζ / Ω ^ 2) :
    ‖kroneckerFactorMatrix wt₁ wt₂ - kroneckerFactorMatrix w₁ w₂‖ ≤
      2 * Real.sqrt 2 * (ζ / Ω) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le hd_pos hΩ
  have h1 := norm_iteratedKroneckerVec_sub_le_two_mul_div hd hwt₁ hw₁ hΩ hζ0 hζ1 happrox₁
  have h2 := norm_iteratedKroneckerVec_sub_le_two_mul_div hd hwt₂ hw₂ hΩ hζ0 hζ1 happrox₂
  calc ‖kroneckerFactorMatrix wt₁ wt₂ - kroneckerFactorMatrix w₁ w₂‖
      ≤ Real.sqrt 2 * (2 * (ζ / Ω)) :=
        frobenius_norm_kroneckerFactorMatrix_sub_le_sqrt_two_mul (by positivity) h1 h2
    _ = 2 * Real.sqrt 2 * (ζ / Ω) := by ring

private theorem abs_dotProduct_le_mul_norm_toLp {N : ℕ} (u v : Fin N → ℝ) :
    |dotProduct u v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = dotProduct u v := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hinner]
  exact abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private theorem transpose_mul_kroneckerFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 0 0 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₁) ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 0 1 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 1 0 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 1 1 =
      dotProduct (iteratedKroneckerVec w₂) (iteratedKroneckerVec w₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, dotProduct]
  · simp [Matrix.mul_apply, dotProduct]
  · simp [Matrix.mul_apply, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, dotProduct]

private theorem transpose_mul_kroneckerFactorMatrix_of_unit {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) :
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 0 0 = 1 ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 0 1 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 1 0 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ∧
    ((kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂) 1 1 = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := transpose_mul_kroneckerFactorMatrix w₁ w₂
  exact ⟨h00.trans hw₁.dotProduct_iteratedKroneckerVec_self, h01, h10,
    h11.trans hw₂.dotProduct_iteratedKroneckerVec_self⟩

private theorem frobenius_norm_sq_sub_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A - B‖ ^ 2 =
      (A 0 0 - B 0 0) ^ 2 + (A 0 1 - B 0 1) ^ 2 +
      ((A 1 0 - B 1 0) ^ 2 + (A 1 1 - B 1 1) ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- Gram residual bound for $\Delta_c := \tilde{W}^T \tilde{W} - W_j^T W_j$ (`article.tex:512-515`):
for $\Omega \ge d \ge 2$, $0 \le \zeta \le 1$, and mode-wise accuracy $\tau = \zeta / \Omega^2$,
$\|\tilde{W}^T \tilde{W} - W_j^T W_j\|_F \le 8 (\zeta / \Omega)$. -/
theorem frobenius_norm_gram_kroneckerFactorMatrix_sub_le {d : ℕ} (hd : 2 ≤ d) {m : Fin d → ℕ}
    {wt₁ wt₂ w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hwt₁ : IsUnitModeFactors wt₁) (hwt₂ : IsUnitModeFactors wt₂)
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    {Ω ζ : ℝ} (hΩ : (d : ℝ) ≤ Ω) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (happrox₁ : ∀ s : Fin d, ‖WithLp.toLp 2 (wt₁ s - w₁ s)‖ ≤ ζ / Ω ^ 2)
    (happrox₂ : ∀ s : Fin d, ‖WithLp.toLp 2 (wt₂ s - w₂ s)‖ ≤ ζ / Ω ^ 2) :
    ‖(kroneckerFactorMatrix wt₁ wt₂)ᵀ * kroneckerFactorMatrix wt₁ wt₂ -
      (kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂‖ ≤ 8 * (ζ / Ω) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le hd_pos hΩ
  have hut₂ : dotProduct (iteratedKroneckerVec wt₂) (iteratedKroneckerVec wt₂) = 1 :=
    hwt₂.dotProduct_iteratedKroneckerVec_self
  have hu₁ : dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₁) = 1 :=
    hw₁.dotProduct_iteratedKroneckerVec_self
  obtain ⟨hWt00, hWt01, hWt10, hWt11⟩ := transpose_mul_kroneckerFactorMatrix_of_unit hwt₁ hwt₂
  obtain ⟨hW00, hW01, hW10, hW11⟩ := transpose_mul_kroneckerFactorMatrix_of_unit hw₁ hw₂
  have hcos : |dotProduct (iteratedKroneckerVec wt₁) (iteratedKroneckerVec wt₂) -
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)| ≤ 4 * (ζ / Ω) := by
    have hsplit : dotProduct (iteratedKroneckerVec wt₁) (iteratedKroneckerVec wt₂) -
        dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) =
        dotProduct (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)
          (iteratedKroneckerVec wt₂) +
        dotProduct (iteratedKroneckerVec w₁)
          (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂) := by
      simp only [sub_dotProduct, dotProduct_sub]; ring
    have hcs1 : |dotProduct (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)
        (iteratedKroneckerVec wt₂)| ≤
        ‖WithLp.toLp 2 (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)‖ := by
      have h := abs_dotProduct_le_mul_norm_toLp
        (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁) (iteratedKroneckerVec wt₂)
      rwa [(norm_toLp_eq_one_iff_dotProduct (iteratedKroneckerVec wt₂)).mpr hut₂, mul_one] at h
    have hcs2 : |dotProduct (iteratedKroneckerVec w₁)
        (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂)| ≤
        ‖WithLp.toLp 2 (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂)‖ := by
      have h := abs_dotProduct_le_mul_norm_toLp (iteratedKroneckerVec w₁)
        (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂)
      rwa [(norm_toLp_eq_one_iff_dotProduct (iteratedKroneckerVec w₁)).mpr hu₁, one_mul] at h
    have hb1 := norm_iteratedKroneckerVec_sub_le_two_mul_div hd hwt₁ hw₁ hΩ hζ0 hζ1 happrox₁
    have hb2 := norm_iteratedKroneckerVec_sub_le_two_mul_div hd hwt₂ hw₂ hΩ hζ0 hζ1 happrox₂
    rw [hsplit]
    linarith [abs_add_le
      (dotProduct (iteratedKroneckerVec wt₁ - iteratedKroneckerVec w₁)
        (iteratedKroneckerVec wt₂))
      (dotProduct (iteratedKroneckerVec w₁)
        (iteratedKroneckerVec wt₂ - iteratedKroneckerVec w₂))]
  have hsq : ‖(kroneckerFactorMatrix wt₁ wt₂)ᵀ * kroneckerFactorMatrix wt₁ wt₂ -
      (kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂‖ ^ 2 =
      2 * (dotProduct (iteratedKroneckerVec wt₁) (iteratedKroneckerVec wt₂) -
        dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)) ^ 2 := by
    rw [frobenius_norm_sq_sub_fin_two, hWt00, hWt01, hWt10, hWt11, hW00, hW01, hW10, hW11]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq]
  have hcos_sq : (dotProduct (iteratedKroneckerVec wt₁) (iteratedKroneckerVec wt₂) -
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)) ^ 2 ≤
      (4 * (ζ / Ω)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  nlinarith

end KroneckerPerturbation

/-! ### 3. Second Singular Value and Orthogonal Projector Perturbation (`article.tex:516-549`) -/

section ProjectorPerturbation

/-- The squared Frobenius norm of any two-column Kronecker factor matrix built from unit mode
factors equals $2$ (`article.tex:524`). -/
theorem frobenius_norm_sq_kroneckerFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) :
    ‖kroneckerFactorMatrix w₁ w₂‖ ^ 2 = 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm, Fin.sum_univ_two]
  have h0 : ∑ p : Fin (∏ s, m s), (kroneckerFactorMatrix w₁ w₂ p 0) ^ 2 =
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₁) := by
    simp [dotProduct, sq]
  have h1 : ∑ p : Fin (∏ s, m s), (kroneckerFactorMatrix w₁ w₂ p 1) ^ 2 =
      dotProduct (iteratedKroneckerVec w₂) (iteratedKroneckerVec w₂) := by
    simp [dotProduct, sq]
  rw [h0, h1, hw₁.dotProduct_iteratedKroneckerVec_self, hw₂.dotProduct_iteratedKroneckerVec_self]
  norm_num

/-- Parseval singular-value identity for any two-column matrix $A \in \mathbb{R}^{M \times 2}$:
$\sigma_1(A)^2 + \sigma_2(A)^2 = \|A\|_F^2$ (`article.tex:524`). -/
theorem singularValue_zero_sq_add_singularValue_one_sq {M : ℕ}
    (A : Matrix (Fin M) (Fin 2) ℝ) :
    A.singularValue 0 ^ 2 + A.singularValue 1 ^ 2 = ‖A‖ ^ 2 := by
  let D := canonicalThinSVD (Aᵀ)
  have hD : D.IsOrderedThinSVD (Aᵀ) := isOrderedThinSVD_canonicalThinSVD (Aᵀ)
  have hsum : ∑ k : Fin (min 2 M), D.s k ^ 2 = ‖A‖ ^ 2 := by
    rw [hD.1.sum_sq_eq_sum_sq_entries, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    rfl
  rcases Nat.lt_trichotomy M 1 with hM0 | rfl | hM2
  · have hM : M = 0 := by omega
    subst hM
    have hA0 : A = 0 := Subsingleton.elim _ _
    simp [hA0]
  · have hmin : min 2 1 = 1 := rfl
    have hs0 : D.s ⟨0, by decide⟩ = A.singularValue 0 := by
      rw [hD.singularValues_eq ⟨0, by decide⟩, ← singularValue_def, singularValue_transpose]
    have hsum1 : ∑ k : Fin (min 2 1), D.s k ^ 2 = A.singularValue 0 ^ 2 := by
      change ∑ k : Fin 1, D.s k ^ 2 = A.singularValue 0 ^ 2
      rw [Fin.sum_univ_one]
      exact congrArg (· ^ 2) hs0
    have hrank : A.rank ≤ 1 := by
      simpa only [Fintype.card_fin] using A.rank_le_card_height
    rw [singularValue_eq_zero_of_rank_le hrank, ← hsum, ← hsum1]
    ring
  · have hmin : min 2 M = 2 := Nat.min_eq_left hM2
    have hsum2 : ∑ k : Fin (min 2 M), D.s k ^ 2 =
        A.singularValue 0 ^ 2 + A.singularValue 1 ^ 2 := by
      rw [← (finCongr hmin).symm.sum_comp, Fin.sum_univ_two]
      have hs0 : D.s ((finCongr hmin).symm 0) = A.singularValue 0 := by
        rw [hD.singularValues_eq, ← singularValue_def, singularValue_transpose]; rfl
      have hs1 : D.s ((finCongr hmin).symm 1) = A.singularValue 1 := by
        rw [hD.singularValues_eq, ← singularValue_def, singularValue_transpose]; rfl
      rw [hs0, hs1]
    linarith

/-- For unit mode factors `w₁, w₂`, the two singular values of $W = \text{kroneckerFactorMatrix }
w_1\,w_2$ satisfy $\sigma_1(W)^2 + \sigma_2(W)^2 = 2$ (`article.tex:524`). -/
theorem singularValue_zero_sq_add_singularValue_one_sq_kroneckerFactorMatrix
    {d : ℕ} {m : Fin d → ℕ} {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂) :
    (kroneckerFactorMatrix w₁ w₂).singularValue 0 ^ 2 +
      (kroneckerFactorMatrix w₁ w₂).singularValue 1 ^ 2 = 2 := by
  rw [singularValue_zero_sq_add_singularValue_one_sq,
    frobenius_norm_sq_kroneckerFactorMatrix hw₁ hw₂]

/-- Exact second singular value identity for a full-rank two-column Kronecker factor matrix
(`article.tex:526-530`): $1 / \sigma_2(W)^2 = (1 + \mathrm{cond}_2(W)^2) / 2$. -/
theorem inv_singularValue_one_sq_kroneckerFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    (hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1) :
    1 / ((kroneckerFactorMatrix w₁ w₂).singularValue 1 ^ 2) =
      (1 + cond2 (kroneckerFactorMatrix w₁ w₂) ^ 2) / 2 := by
  let W := kroneckerFactorMatrix w₁ w₂
  have hsum := singularValue_zero_sq_add_singularValue_one_sq_kroneckerFactorMatrix hw₁ hw₂
  have hne : W.singularValue 1 ≠ 0 := hpos.ne'
  have hcond : W.singularValue 0 = cond2 W * W.singularValue 1 := by
    rw [cond2_def, div_mul_cancel₀ _ hne]
  have h2 : (1 + cond2 W ^ 2) * W.singularValue 1 ^ 2 = 2 := by
    calc (1 + cond2 W ^ 2) * W.singularValue 1 ^ 2
        = (cond2 W * W.singularValue 1) ^ 2 + W.singularValue 1 ^ 2 := by ring
      _ = 2 := by rw [← hcond]; exact hsum
  rw [div_eq_div_iff (pow_ne_zero 2 hne) two_ne_zero]
  linarith

/-- Second singular value bound under a condition-number cap $\mathrm{cond}_2(W) \le \Omega$
(`article.tex:530`): $1 / \sigma_2(W)^2 \le (1 + \Omega^2) / 2$. -/
theorem inv_singularValue_one_sq_kroneckerFactorMatrix_le {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ} {Ω : ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    (hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1)
    (hcond : cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω) :
    1 / ((kroneckerFactorMatrix w₁ w₂).singularValue 1 ^ 2) ≤ (1 + Ω ^ 2) / 2 := by
  rw [inv_singularValue_one_sq_kroneckerFactorMatrix hw₁ hw₂ hpos]
  have hsq : cond2 (kroneckerFactorMatrix w₁ w₂) ^ 2 ≤ Ω ^ 2 :=
    pow_le_pow_left₀ (cond2_nonneg _) hcond 2
  linarith

/-- For $\Omega \ge 1$ and $\mathrm{cond}_2(W) \le \Omega$, the second singular value of a
full-rank two-column Kronecker factor matrix satisfies $1 / \Omega \le \sigma_2(W)$. -/
theorem one_div_le_singularValue_one_kroneckerFactorMatrix {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ} {Ω : ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    (hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1)
    (hΩ1 : 1 ≤ Ω) (hcond : cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω) :
    1 / Ω ≤ (kroneckerFactorMatrix w₁ w₂).singularValue 1 := by
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ1
  have hinv_sq : 1 / ((kroneckerFactorMatrix w₁ w₂).singularValue 1 ^ 2) ≤ Ω ^ 2 := by
    have h1 := inv_singularValue_one_sq_kroneckerFactorMatrix_le hw₁ hw₂ hpos hcond
    have h2 : 1 ≤ Ω ^ 2 := by nlinarith
    linarith
  have hsq : (1 / Ω) ^ 2 ≤ (kroneckerFactorMatrix w₁ w₂).singularValue 1 ^ 2 := by
    rw [div_pow, one_pow, div_le_iff₀ (pow_pos hΩ_pos 2)]
    have h3 := (div_le_iff₀ (pow_pos hpos 2)).mp hinv_sq
    linarith
  exact (sq_le_sq₀ (by positivity) hpos.le).mp hsq

/-- By Weyl's singular value perturbation inequality, if $\|\tilde{W} - W_j\|_F <
\sigma_2(\tilde{W})$, then $\sigma_2(W_j) > 0$. -/
theorem singularValue_one_pos_of_frobenius_norm_sub_lt {M : ℕ}
    {Wt W_j : Matrix (Fin M) (Fin 2) ℝ}
    (hpert : ‖Wt - W_j‖ < Wt.singularValue 1) :
    0 < W_j.singularValue 1 := by
  have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le_frobenius_norm Wt W_j 1)).1
  linarith

private theorem frobenius_norm_sq_eq_trace {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Exact Frobenius identity for two rank-two orthogonal projectors $P = \tilde{Q} \tilde{Q}^T$
and $P_j = Q_j Q_j^T$: $\|\tilde{Q} \tilde{Q}^T - Q_j Q_j^T\|_F^2 =
2 \|(I - Q_j Q_j^T) \tilde{Q}\|_F^2$. -/
theorem sq_frobenius_norm_proj_sub_eq_two_mul_sq_one_sub_proj_mul {M : ℕ}
    {Qt Q_j : Matrix (Fin M) (Fin 2) ℝ}
    (hQt : Qt.IsOrthonormalCols) (hQj : Q_j.IsOrthonormalCols) :
    ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ^ 2 = 2 * ‖(1 - Q_j * Q_jᵀ) * Qt‖ ^ 2 := by
  have hQt' : Qtᵀ * Qt = 1 := isOrthonormalCols_iff.mp hQt
  have hQj' : Q_jᵀ * Q_j = 1 := isOrthonormalCols_iff.mp hQj
  let P₁ : Matrix (Fin M) (Fin M) ℝ := Qt * Qtᵀ
  let P₂ : Matrix (Fin M) (Fin M) ℝ := Q_j * Q_jᵀ
  have hP₁_symm : P₁ᵀ = P₁ := by simp [P₁, transpose_mul]
  have hP₂_symm : P₂ᵀ = P₂ := by simp [P₂, transpose_mul]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = Qt * (Qtᵀ * Qt) * Qtᵀ := by simp only [P₁, Matrix.mul_assoc]
      _ = P₁ := by rw [hQt', Matrix.mul_one]
  have hP₂_idem : P₂ * P₂ = P₂ := by
    calc P₂ * P₂ = Q_j * (Q_jᵀ * Q_j) * Q_jᵀ := by simp only [P₂, Matrix.mul_assoc]
      _ = P₂ := by rw [hQj', Matrix.mul_one]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    simp [Matrix.trace]
  have hP₁_tr : P₁.trace = 2 := by
    rw [show P₁ = Qt * Qtᵀ from rfl, Matrix.trace_mul_comm, hQt', htr1]
  have hP₂_tr : P₂.trace = 2 := by
    rw [show P₂ = Q_j * Q_jᵀ from rfl, Matrix.trace_mul_comm, hQj', htr1]
  have hLHS : ‖P₁ - P₂‖ ^ 2 = 4 - 2 * (P₁ * P₂).trace := by
    rw [frobenius_norm_sq_eq_trace, transpose_sub, hP₁_symm, hP₂_symm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₁_idem, hP₂_idem,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm P₂ P₁, hP₁_tr, hP₂_tr]
    ring
  have hRHS : ‖(1 - P₂) * Qt‖ ^ 2 = 2 - (P₁ * P₂).trace := by
    have h1P₂ : (1 - P₂)ᵀ * (1 - P₂) = 1 - P₂ := by
      rw [transpose_sub, transpose_one, hP₂_symm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂_idem, Matrix.one_mul,
        sub_self, sub_zero]
    have hcomp : ((1 - P₂) * Qt)ᵀ * ((1 - P₂) * Qt) = 1 - Qtᵀ * P₂ * Qt := by
      calc ((1 - P₂) * Qt)ᵀ * ((1 - P₂) * Qt)
          = Qtᵀ * ((1 - P₂)ᵀ * (1 - P₂)) * Qt := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Qtᵀ * (1 - P₂) * Qt := by rw [h1P₂]
        _ = 1 - Qtᵀ * P₂ * Qt := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQt']
    have htr_cross : (Qtᵀ * P₂ * Qt).trace = (P₁ * P₂).trace := by
      rw [Matrix.trace_mul_comm (Qtᵀ * P₂) Qt, ← Matrix.mul_assoc,
        show Qt * Qtᵀ = P₁ from rfl]
    rw [frobenius_norm_sq_eq_trace, hcomp, Matrix.trace_sub, htr1, htr_cross]
  change ‖P₁ - P₂‖ ^ 2 = 2 * ‖(1 - P₂) * Qt‖ ^ 2
  linarith

private theorem mul_inv_eq_one_and_spectralNorm_inv_le_of_singularValue_one_pos
    {Rt : Matrix (Fin 2) (Fin 2) ℝ} (hpos : 0 < Rt.singularValue 1) :
    Rt * Rt⁻¹ = 1 ∧ spectralNorm Rt⁻¹ ≤ (Rt.singularValue 1)⁻¹ := by
  have hstretch : ∀ x : EuclideanSpace ℝ (Fin 2),
      Rt.singularValue 1 * ‖x‖ ≤ ‖Rt.toEuclideanLin x‖ :=
    singularValue_min_mul_norm_le_norm_apply (by decide : 1 ≤ 2) Rt
  let S : Matrix (Fin 2) (Fin 2) ℝ := Rtᵀ * Rt
  have hS_symm : Sᵀ = S := by simp [S, transpose_mul]
  have hS_quad : ∀ x : EuclideanSpace ℝ (Fin 2),
      Rt.singularValue 1 ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hinner : ⟪x, S.toEuclideanLin x⟫_ℝ = ‖Rt.toEuclideanLin x‖ ^ 2 := by
      have hconj : Rtᵀ = Rtᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      have hmul : S.toEuclideanLin x = Rtᵀ.toEuclideanLin (Rt.toEuclideanLin x) := by
        ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Rtᵀ Rt) i).symm
      rw [hmul, hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [hinner, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hstretch x) 2
  obtain ⟨S_sqrt, S_inv_sqrt, S_inv, _, _, hS_mul, hSinv_mul, _, hSis_mul, _, _, _, _⟩ :=
    exists_sqrt_inv_of_quad_ge hpos hS_symm hS_quad
  have hleft : (S_inv * Rtᵀ) * Rt = 1 := by
    calc (S_inv * Rtᵀ) * Rt = S_inv * S := by simp only [S, Matrix.mul_assoc]
      _ = S_inv * (S * (S_inv_sqrt * S_sqrt)) := by rw [hSis_mul, Matrix.mul_one]
      _ = (S_inv * (S * S_inv_sqrt)) * S_sqrt := by simp only [Matrix.mul_assoc]
      _ = (S_inv * S_sqrt) * S_sqrt := by rw [hS_mul]
      _ = S_inv_sqrt * S_sqrt := by rw [hSinv_mul]
      _ = 1 := hSis_mul
  have hdet_ne : Rt.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hleft
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmul_inv_one : Rt * Rt⁻¹ = 1 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, Ring.inverse_eq_inv,
      inv_mul_cancel₀ hdet_ne, one_smul]
  refine ⟨hmul_inv_one, (spectralNorm_le_iff (inv_nonneg.mpr hpos.le)).mpr fun y ↦ ?_⟩
  have hmul_inv : Rt.toEuclideanLin (Rt⁻¹.toEuclideanLin y) = y := by
    have h1 : Rt.toEuclideanLin (Rt⁻¹.toEuclideanLin y) = (Rt * Rt⁻¹).toEuclideanLin y := by
      ext i; exact congrFun (Matrix.mulVec_mulVec y.ofLp Rt Rt⁻¹) i
    rw [h1, hmul_inv_one]
    ext i; exact congrFun (Matrix.one_mulVec y.ofLp) i
  have hst := hstretch (Rt⁻¹.toEuclideanLin y)
  rw [hmul_inv, mul_comm] at hst
  exact (le_inv_mul_iff₀' hpos).mpr hst

/-- Complementary projection identity for QR factorizations $\tilde{W} = \tilde{Q} \tilde{R}$ and
$W_j = Q_j R_j$: $(I - Q_j Q_j^T) \tilde{Q} = (I - Q_j Q_j^T) (\tilde{W} - W_j) \tilde{R}^{-1}$. -/
theorem one_sub_proj_mul_eq_one_sub_proj_mul_sub_mul_inv {M : ℕ}
    {Qt Q_j Wt W_j : Matrix (Fin M) (Fin 2) ℝ} {Rt R_j : Matrix (Fin 2) (Fin 2) ℝ}
    (hQt : Qt.IsOrthonormalCols) (hQj : Q_j.IsOrthonormalCols)
    (hWt : Wt = Qt * Rt) (hWj : W_j = Q_j * R_j) (hpos : 0 < Wt.singularValue 1) :
    (1 - Q_j * Q_jᵀ) * Qt = (1 - Q_j * Q_jᵀ) * (Wt - W_j) * Rt⁻¹ := by
  have hRt_pos : 0 < Rt.singularValue 1 := by
    rwa [hWt, hQt.singularValue_mul_left] at hpos
  have hRt_inv : Rt * Rt⁻¹ = 1 :=
    (mul_inv_eq_one_and_spectralNorm_inv_le_of_singularValue_one_pos hRt_pos).1
  have hann : (1 - Q_j * Q_jᵀ) * W_j = 0 := by
    calc (1 - Q_j * Q_jᵀ) * W_j
        = Q_j * R_j - Q_j * (Q_jᵀ * Q_j) * R_j := by
          rw [hWj, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [isOrthonormalCols_iff.mp hQj, Matrix.mul_one, sub_self]
  calc (1 - Q_j * Q_jᵀ) * Qt
      = (1 - Q_j * Q_jᵀ) * Qt * (Rt * Rt⁻¹) := by
        rw [hRt_inv, Matrix.mul_one]
    _ = (1 - Q_j * Q_jᵀ) * Wt * Rt⁻¹ := by
        rw [hWt]; simp only [Matrix.mul_assoc]
    _ = (1 - Q_j * Q_jᵀ) * (Wt - W_j) * Rt⁻¹ := by
        rw [Matrix.mul_sub, hann, sub_zero]

/-- Rank-two orthogonal projector perturbation bound (`article.tex:516-549`): if
$\tilde{W} = \tilde{Q} \tilde{R}$ and $W_j = Q_j R_j$ with $\tilde{Q}, Q_j$ having orthonormal
columns and $\sigma_2(\tilde{W}) > 0$, then
$\|\tilde{Q} \tilde{Q}^T - Q_j Q_j^T\|_F \le \sqrt{2} \|\tilde{W} - W_j\|_F /
\sigma_2(\tilde{W})$. -/
theorem frobenius_norm_proj_sub_le_sqrt_two_mul_div_singularValue_one {M : ℕ}
    {Qt Q_j Wt W_j : Matrix (Fin M) (Fin 2) ℝ} {Rt R_j : Matrix (Fin 2) (Fin 2) ℝ}
    (hQt : Qt.IsOrthonormalCols) (hQj : Q_j.IsOrthonormalCols)
    (hWt : Wt = Qt * Rt) (hWj : W_j = Q_j * R_j) (hpos : 0 < Wt.singularValue 1) :
    ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ≤ Real.sqrt 2 * ‖Wt - W_j‖ / Wt.singularValue 1 := by
  have hRt_eq : Wt.singularValue 1 = Rt.singularValue 1 := by
    rw [hWt, hQt.singularValue_mul_left]
  have hRt_pos : 0 < Rt.singularValue 1 := hRt_eq ▸ hpos
  have hRt_inv : spectralNorm Rt⁻¹ ≤ (Wt.singularValue 1)⁻¹ := by
    rw [hRt_eq]
    exact (mul_inv_eq_one_and_spectralNorm_inv_le_of_singularValue_one_pos hRt_pos).2
  have hcomp_le : ‖(1 - Q_j * Q_jᵀ) * Qt‖ ≤ ‖Wt - W_j‖ / Wt.singularValue 1 := by
    rw [one_sub_proj_mul_eq_one_sub_proj_mul_sub_mul_inv hQt hQj hWt hWj hpos]
    calc ‖(1 - Q_j * Q_jᵀ) * (Wt - W_j) * Rt⁻¹‖
        ≤ ‖(1 - Q_j * Q_jᵀ) * (Wt - W_j)‖ * spectralNorm Rt⁻¹ :=
          frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (spectralNorm (1 - Q_j * Q_jᵀ) * ‖Wt - W_j‖) * (Wt.singularValue 1)⁻¹ :=
          mul_le_mul (frobenius_norm_mul_le_spectralNorm_mul _ _) hRt_inv
            (spectralNorm_nonneg _)
            (mul_nonneg (spectralNorm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * ‖Wt - W_j‖) * (Wt.singularValue 1)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQj.spectralNorm_one_sub_mul_transpose_self_le_one
              (norm_nonneg _))
            (inv_nonneg.mpr hpos.le)
      _ = ‖Wt - W_j‖ / Wt.singularValue 1 := by rw [one_mul, div_eq_mul_inv]
  have hproj_eq : ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ = Real.sqrt 2 * ‖(1 - Q_j * Q_jᵀ) * Qt‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [sq_frobenius_norm_proj_sub_eq_two_mul_sq_one_sub_proj_mul hQt hQj, mul_pow,
      Real.sq_sqrt zero_le_two]
  rw [hproj_eq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hcomp_le (Real.sqrt_nonneg 2)

end ProjectorPerturbation

/-! ### 4. Lemma 4.5: Finite Projector Embeddings (`\label{lemma:embedding}`) -/

section FiniteProjectorEmbedding

private theorem exists_q2Infty_of_singularValue_one_pos {d : ℕ} {m : Fin d → ℕ}
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    (hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1) :
    ∃ (Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Q ∈ q2Infty m ∧ Q.IsOrthonormalCols ∧ kroneckerFactorMatrix w₁ w₂ = Q * R := by
  let W := kroneckerFactorMatrix w₁ w₂
  have hlt_rank : 1 < W.rank := (singularValue_pos_iff W 1).mp hpos
  have hle_rank : W.rank ≤ 2 := by
    simpa only [Fintype.card_fin] using W.rank_le_card_width
  have hW_rank : W.rank = 2 := by omega
  have hle_M : 2 ≤ Fintype.card (Fin (∏ s, m s)) :=
    hW_rank ▸ W.rank_le_card_height
  obtain ⟨Q, hQ_top⟩ := exists_isTopLeftSingularBasis W hle_M
  obtain ⟨hQ_orth, hQW⟩ := (isTopLeftSingularBasis_iff_of_rank_eq hW_rank Q).mp hQ_top
  refine ⟨Q, Qᵀ * W, mem_q2Infty_iff.mpr ?_, hQ_orth, ?_⟩
  · exact ⟨hQ_orth, w₁, w₂, Qᵀ * W, hw₁, hw₂, by rw [← Matrix.mul_assoc, hQW], hpos⟩
  · rw [← Matrix.mul_assoc, hQW]

/-- For $d \ge 1$, $m \ge 2$, and $\Omega \ge 1$, the conditioned rank-two orthonormal basis set
$\mathcal{Q}_{2,\Omega}$ is nonempty (witnessed by two orthogonal standard-basis Kronecker columns
with $\sigma_1 = \sigma_2 = 1$ and $\mathrm{cond}_2 = 1 \le \Omega$). -/
theorem q2Omega_nonempty {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {Ω : ℝ} (hΩ : 1 ≤ Ω) :
    (q2Omega (fun _ : Fin d ↦ m) Ω).Nonempty := by
  let e₀ : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin m → ℝ := Pi.single ⟨1, by omega⟩ 1
  let w₁ : Fin d → Fin m → ℝ := fun _ ↦ e₀
  let w₂ : Fin d → Fin m → ℝ := fun _ ↦ e₁
  have hw₁ : IsUnitModeFactors (m := fun _ : Fin d ↦ m) w₁ :=
    isUnitModeFactors_iff.mpr fun _ ↦ by simp [w₁, e₀]
  have hw₂ : IsUnitModeFactors (m := fun _ : Fin d ↦ m) w₂ :=
    isUnitModeFactors_iff.mpr fun _ ↦ by simp [w₂, e₁]
  have horth_vec : dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) = 0 := by
    rw [dotProduct_iteratedKroneckerVec]
    have h0 : dotProduct (w₁ ⟨0, hd⟩) (w₂ ⟨0, hd⟩) = 0 := by
      simp [w₁, w₂, e₀, e₁]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) h0
  let W := kroneckerFactorMatrix w₁ w₂
  have hW_orth : W.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [W, Matrix.mul_apply, dotProduct] using hw₁.dotProduct_iteratedKroneckerVec_self
    · simpa [W, Matrix.mul_apply, dotProduct] using horth_vec
    · have hcomm : dotProduct (iteratedKroneckerVec w₂) (iteratedKroneckerVec w₁) = 0 := by
        rw [dotProduct_comm, horth_vec]
      simpa [W, Matrix.mul_apply, dotProduct] using hcomm
    · simpa [W, Matrix.mul_apply, dotProduct] using hw₂.dotProduct_iteratedKroneckerVec_self
  have hW_frob : ‖W‖ ^ 2 = 2 := frobenius_norm_sq_kroneckerFactorMatrix hw₁ hw₂
  have hW_sum := singularValue_zero_sq_add_singularValue_one_sq W
  have hW_sv0 : W.singularValue 0 ≤ 1 := by
    rw [singularValue_zero_eq_spectralNorm]
    exact hW_orth.spectralNorm_le_one
  have hW_sv1_le : W.singularValue 1 ≤ W.singularValue 0 :=
    W.singularValue_antitone (by decide : (0 : ℕ) ≤ 1)
  have hW_sv0_sq : W.singularValue 0 ^ 2 ≤ 1 := by
    nlinarith [W.singularValue_nonneg 0]
  have hW_sv1_sq : W.singularValue 1 ^ 2 = 1 := by
    have hle : W.singularValue 1 ^ 2 ≤ 1 := by nlinarith [W.singularValue_nonneg 1]
    linarith
  have hW_sv0_sq_eq : W.singularValue 0 ^ 2 = 1 := by linarith
  have hW_sv1_eq : W.singularValue 1 = 1 := by
    nlinarith [W.singularValue_nonneg 1]
  have hW_sv0_eq : W.singularValue 0 = 1 := by
    nlinarith [W.singularValue_nonneg 0]
  have hW_cond : cond2 W ≤ Ω := by
    rw [cond2_def, hW_sv0_eq, hW_sv1_eq, div_one]
    exact hΩ
  refine ⟨W, mem_q2Omega_iff.mpr
    ⟨hW_orth, w₁, w₂, 1, hw₁, hw₂, (Matrix.mul_one W).symm, ?_, hW_cond⟩⟩
  linarith

/-- **Lemma 4.5: Finite projector embeddings** with explicit constant $\mu = 24$
(`\label{lemma:embedding}`, `\label{eq:projdiff}`, `article.tex:479-556`): for any $d \ge 2$,
$m \ge 2$, $\Omega \ge d$, and $0 < \zeta \le 1$, there exists a nonempty finite set of bases
$S \subseteq \mathcal{Q}_{2,\infty}$ of cardinality at most $(24 \Omega^2 / \zeta)^{2 m d}$ such
that every $\tilde{Q} \in \mathcal{Q}_{2,\Omega}$ is approximated within $\zeta$ in both Frobenius
and spectral projector norm. -/
theorem exists_finite_projector_embedding_twenty_four {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {Ω ζ : ℝ} (hΩ : (d : ℝ) ≤ Ω) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ S : Finset (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ),
      (S : Set (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)) ⊆
        q2Infty (fun _ : Fin d ↦ m) ∧
      1 ≤ S.card ∧
      (S.card : ℝ) ≤ (24 * Ω ^ 2 / ζ) ^ (2 * m * d) ∧
      ∀ Qt ∈ q2Omega (fun _ : Fin d ↦ m) Ω,
        ∃ Q_j ∈ S,
          ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ≤ ζ ∧
          spectralNorm (Qt * Qtᵀ - Q_j * Q_jᵀ) ≤ ζ := by
  classical
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hΩ_ge_two : 2 ≤ Ω := hd_ge_two.trans hΩ
  have hΩ_ge_one : 1 ≤ Ω := by linarith
  have hΩ_pos : 0 < Ω := by linarith
  let ζ' : ℝ := ζ / 4
  have hζ'0 : 0 < ζ' := by positivity
  have hζ'1 : ζ' ≤ 1 := by dsimp [ζ']; linarith
  let τ : ℝ := ζ' / Ω ^ 2
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    rw [div_le_one (pow_pos hΩ_pos 2)]
    nlinarith
  obtain ⟨G_pair, hG_unit, hG_cov, _, hG_card⟩ :=
    exists_unitModeFactorPair_finset_net d m (by omega : 1 ≤ m) hτ0 hτ1
  let G_full := G_pair.filter fun p ↦
    0 < (kroneckerFactorMatrix (m := fun _ : Fin d ↦ m) p.1 p.2).singularValue 1
  have hfull_basis : ∀ p ∈ G_full,
      ∃ (Q : Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        Q ∈ q2Infty (fun _ : Fin d ↦ m) ∧ Q.IsOrthonormalCols ∧
        kroneckerFactorMatrix p.1 p.2 = Q * R := fun p hp ↦ by
    have hpG := (Finset.mem_filter.mp hp).1
    have hp_pos := (Finset.mem_filter.mp hp).2
    exact exists_q2Infty_of_singularValue_one_pos (hG_unit p hpG).1 (hG_unit p hpG).2 hp_pos
  let pickQ : (Fin d → Fin m → ℝ) × (Fin d → Fin m → ℝ) →
      Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ :=
    fun p ↦ if hp : p ∈ G_full then (hfull_basis p hp).choose else 0
  let S : Finset (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ) := G_full.image pickQ
  have hS_sub : (S : Set (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)) ⊆
      q2Infty (fun _ : Fin d ↦ m) := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
    simpa only [pickQ, dite_eq_left hp] using (hfull_basis p hp).choose_spec.choose_spec.1
  have hS_cov : ∀ Qt ∈ q2Omega (fun _ : Fin d ↦ m) Ω,
      ∃ Q_j ∈ S,
        ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ≤ ζ ∧
        spectralNorm (Qt * Qtᵀ - Q_j * Q_jᵀ) ≤ ζ := by
    intro Qt hQt_mem
    rcases mem_q2Omega_iff.mp hQt_mem with
      ⟨hQt_orth, wt₁, wt₂, Rt, hwt₁, hwt₂, hWt, hWt_pos, hWt_cond⟩
    obtain ⟨p, hpG, hp1, hp2⟩ := hG_cov wt₁ wt₂ hwt₁ hwt₂
    obtain ⟨hw₁, hw₂⟩ := hG_unit p hpG
    let Wt := kroneckerFactorMatrix wt₁ wt₂
    let W_j := kroneckerFactorMatrix p.1 p.2
    have hΔb : ‖Wt - W_j‖ ≤ 2 * Real.sqrt 2 * (ζ' / Ω) :=
      frobenius_norm_kroneckerFactorMatrix_sub_le hd hwt₁ hwt₂ hw₁ hw₂ hΩ hζ'0.le hζ'1 hp1 hp2
    have hσ_low : 1 / Ω ≤ Wt.singularValue 1 :=
      one_div_le_singularValue_one_kroneckerFactorMatrix hwt₁ hwt₂ hWt_pos hΩ_ge_one hWt_cond
    have hsqrt2_lt : Real.sqrt 2 < 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg 2) zero_le_two).mp
        (by rw [Real.sq_sqrt zero_le_two]; norm_num)
    have hΔb_lt : ‖Wt - W_j‖ < Wt.singularValue 1 := by
      have h1 : 2 * Real.sqrt 2 * (ζ' / Ω) = (Real.sqrt 2 / 2) * (ζ / Ω) := by
        dsimp [ζ']; ring
      have h2 : (Real.sqrt 2 / 2) * (ζ / Ω) ≤ (Real.sqrt 2 / 2) * (1 / Ω) := by
        gcongr
      have h3 : (Real.sqrt 2 / 2) * (1 / Ω) < 1 * (1 / Ω) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith
    have hWj_pos : 0 < W_j.singularValue 1 :=
      singularValue_one_pos_of_frobenius_norm_sub_lt hΔb_lt
    have hp_full : p ∈ G_full := Finset.mem_filter.mpr ⟨hpG, hWj_pos⟩
    let Q_j := pickQ p
    have hQj_mem : Q_j ∈ S := Finset.mem_image_of_mem pickQ hp_full
    have hQj_eq : Q_j = (hfull_basis p hp_full).choose := by
      simp [Q_j, pickQ, hp_full]
    let R_j := (hfull_basis p hp_full).choose_spec.choose
    have hQj_orth : Q_j.IsOrthonormalCols := by
      rw [hQj_eq]
      exact (hfull_basis p hp_full).choose_spec.choose_spec.2.1
    have hWj_eq : W_j = Q_j * R_j := by
      rw [hQj_eq]
      exact (hfull_basis p hp_full).choose_spec.choose_spec.2.2
    have hproj_frob : ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ≤ ζ := by
      have hp_bound :=
        frobenius_norm_proj_sub_le_sqrt_two_mul_div_singularValue_one
          hQt_orth hQj_orth hWt hWj_eq hWt_pos
      have hinv_le : (Wt.singularValue 1)⁻¹ ≤ Ω := by
        rw [← one_div, div_le_iff₀ hWt_pos]
        linarith [(div_le_iff₀ hΩ_pos).mp hσ_low]
      calc ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖
          ≤ (Real.sqrt 2 * ‖Wt - W_j‖) * (Wt.singularValue 1)⁻¹ := by
            simpa only [div_eq_mul_inv] using hp_bound
        _ ≤ (Real.sqrt 2 * (2 * Real.sqrt 2 * (ζ' / Ω))) * Ω :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΔb (Real.sqrt_nonneg 2)) hinv_le
              (inv_nonneg.mpr hWt_pos.le) (by positivity)
        _ = (Real.sqrt 2 * Real.sqrt 2) * (2 * (ζ' / Ω) * Ω) := by ring
        _ = ζ := by
            rw [Real.mul_self_sqrt zero_le_two]
            dsimp [ζ']
            field_simp [hΩ_pos.ne']
            ring
    refine ⟨Q_j, hQj_mem, hproj_frob, (spectralNorm_le_frobenius_norm _).trans hproj_frob⟩
  have hS_pos : 1 ≤ S.card := by
    obtain ⟨Q₀, hQ₀⟩ := q2Omega_nonempty (by omega : 1 ≤ d) hm hΩ_ge_one
    obtain ⟨Q_j, hQj_mem, _⟩ := hS_cov Q₀ hQ₀
    exact Finset.Nonempty.card_pos ⟨Q_j, hQj_mem⟩
  have hS_card : (S.card : ℝ) ≤ (24 * Ω ^ 2 / ζ) ^ (2 * m * d) := by
    have h6τ : 6 / τ = 24 * Ω ^ 2 / ζ := by
      dsimp [τ, ζ']
      field_simp [hΩ_pos.ne', hζ0.ne']
      ring
    calc (S.card : ℝ)
        ≤ (G_full.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (G_pair.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (6 / τ) ^ (2 * m * d) := hG_card
      _ = (24 * Ω ^ 2 / ζ) ^ (2 * m * d) := by rw [h6τ]
  exact ⟨S, hS_sub, hS_pos, hS_card, hS_cov⟩

/-- **Lemma 4.5: Finite projector embeddings** (`\label{lemma:embedding}`, `\label{eq:projdiff}`,
`article.tex:479-556`): there exists an absolute constant $\mu > 0$ ($\mu = 24$) such that for
all $d \ge 2$, $m \ge 2$, $\Omega \ge d$, and $0 < \zeta \le 1$, there exists a nonempty finite
set of bases $S \subseteq \mathcal{Q}_{2,\infty}$ of cardinality at most
$(\mu \Omega^2 / \zeta)^{2 m d}$ covering $\mathcal{Q}_{2,\Omega}$ within projector Frobenius
(and spectral) distance $\zeta$. -/
theorem exists_finite_projector_embedding :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {d m : ℕ}, 2 ≤ d → 2 ≤ m → ∀ {Ω ζ : ℝ},
        (d : ℝ) ≤ Ω → 0 < ζ → ζ ≤ 1 →
        ∃ S : Finset (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ),
          (S : Set (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)) ⊆
            q2Infty (fun _ : Fin d ↦ m) ∧
          1 ≤ S.card ∧
          (S.card : ℝ) ≤ (μ * Ω ^ 2 / ζ) ^ (2 * m * d) ∧
          ∀ Qt ∈ q2Omega (fun _ : Fin d ↦ m) Ω,
            ∃ Q_j ∈ S,
              ‖Qt * Qtᵀ - Q_j * Q_jᵀ‖ ≤ ζ ∧
              spectralNorm (Qt * Qtᵀ - Q_j * Q_jᵀ) ≤ ζ := by
  refine ⟨24, by norm_num, ?_⟩
  intro d m hd hm Ω ζ hΩ hζ0 hζ1
  exact exists_finite_projector_embedding_twenty_four hd hm hΩ hζ0 hζ1

end FiniteProjectorEmbedding

end Papers.arxiv_2312_02088
