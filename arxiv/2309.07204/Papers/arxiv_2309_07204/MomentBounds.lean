module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.HighTorsionBound

/-!
# Moment Bounds for $\ell$-Torsion in Ideal Class Groups of Number Field Families

This module formalizes Theorem 1.1 (`\label{thm:main}`) and Equations `(1.12)` and `(1.14)`
(`\label{eqn:moment2}`, `\label{eqn:moment3}`) of Peter Koymans and Jesse Thorner, *Bounds for
moments of $\ell$-torsion in class groups* (`TorsionV7.tex`,
lines 230–268 and 598–620), via `NumberField.lemkeOliverThornerZaman_primeCount`:

1. **Uniform moment bounds (`\label{thm:main}`, Theorem 1.1, and `(1.12)` `\label{eqn:moment2}`)**:
   `exists_sum_classGroupTorsionCard_rpow_le` partitions $\mathcal{S}(Q)$ into exponential shells
   $B_\ell(Q; e^j)$ (`torsionShell`) and proves for all $r > 0$ and $\varepsilon > 0$, uniformly in
   $\mathcal{S} \subseteq \mathscr{F}_k$ and $Q \ge 1$ (without $\alpha_{\mathcal{S}}$-dependence),
   $$\sum_{K \in \mathcal{S}(Q)} |\mathrm{Cl}_K[\ell]|^r \ll_{d, k, \ell, r, \varepsilon}
     Q^{r/2 + \varepsilon}\left(1 + |\mathcal{S}(Q)|^{1 - r / R}\right).$$
   For $r \ge R$, `exists_sum_classGroupTorsionCard_rpow_le_of_ge` deduces the window-size-free
   bound $\ll Q^{r/2 + \varepsilon}$.
2. **Quadratic first moment over $\mathbb{Q}$ (`(1.14)` `\label{eqn:moment3}`) and joint witness**:
   `exists_sum_classGroupTorsionCard_quadratic_rat_le` combines the $p = 2, r = 1$ specialization
   with the linear upper bound `NumberField.ncard_dyadicDiscrWindow_extFamily_rat_two_le` to yield
   $$\sum_{K \in \mathscr{F}_{\mathbb{Q}}^2(Q)} |\mathrm{Cl}_K[\ell]| \ll_{\ell, \varepsilon}
     Q^{3/2 - 1/(\ell + 1) + \varepsilon},$$
   and `rat_quadratic_moment_joint_witness` verifies non-vacuity on $\mathbb{Q}(\sqrt{5}) \subset
   \mathbb{C}$ at $Q = 4$.

## Main declarations

- `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_rpow_le`,
  `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_rpow_le_symmetric`,
  `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_rpow_le_prime_degree`.
- `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_rpow_le_of_ge`,
  `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_rpow_le_full_of_ge`.
- `Papers.arxiv_2309_07204.exists_sum_classGroupTorsionCard_quadratic_rat_le`,
  `Papers.arxiv_2309_07204.rat_quadratic_moment_joint_witness`.

## Source correspondence

- `TorsionV7.tex`:
  - Section 5, lines 598–619, and Section 1, lines 230–236 (`\label{thm:main}`, Theorem 1.1):
    `exists_sum_classGroupTorsionCard_rpow_le`,
    `exists_sum_classGroupTorsionCard_rpow_le_symmetric`,
    `exists_sum_classGroupTorsionCard_rpow_le_prime_degree`.
  - Section 1, lines 242–246 (`\label{eqn:moment2}`, Equation `(1.12)`):
    `exists_sum_classGroupTorsionCard_rpow_le_of_ge`,
    `exists_sum_classGroupTorsionCard_rpow_le_full_of_ge`.
  - Section 1, lines 263–267 (`\label{eqn:moment3}`, Equation `(1.14)`):
    `exists_sum_classGroupTorsionCard_quadratic_rat_le`,
    `rat_quadratic_moment_joint_witness`.

## Formalization notes

In `TorsionV7.tex` lines 599 and 602, the paper writes
$B_\ell(Q; H) := \{K \in \mathcal{S} : H \le |\mathrm{Cl}_K[\ell]| < e H\}$ and
$\sum_{K \in \mathcal{S}} |\mathrm{Cl}_K[\ell]|^r$, omitting the dyadic window `(Q)` on
$\mathcal{S}$ (see `erratum_highTorsionSet_unwindowed_infinite`). All moment theorems here sum
over `NumberField.dyadicDiscrWindow S Q` as intended throughout Sections 1 and 5.
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2309_07204

/-! ### 1. Auxiliary Analytic Inequalities -/

section AnalyticHelpers

private lemma exists_log_rpow_le_mul_rpow_one {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 1 ≤ x → Real.log x ≤ C * x ^ η := by
  refine ⟨η⁻¹, inv_pos.mpr hη, fun {x} hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hexp : η * Real.log x ≤ x ^ η := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) η]
    linarith [Real.add_one_le_exp (η * Real.log x)]
  have h1 : Real.log x = η⁻¹ * (η * Real.log x) := by field_simp [hη.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hη.le)

private lemma min_le_rpow_mul_rpow {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ a ^ (1 - t) * b ^ t := by
  have hm : 0 ≤ min a b := le_min ha hb
  calc min a b
      = (min a b) ^ ((1 - t) + t) := by rw [sub_add_cancel, Real.rpow_one]
    _ = (min a b) ^ (1 - t) * (min a b) ^ t := Real.rpow_add' hm (by linarith)
    _ ≤ a ^ (1 - t) * b ^ t :=
        mul_le_mul (Real.rpow_le_rpow hm (min_le_left a b) (by linarith))
          (Real.rpow_le_rpow hm (min_le_right a b) ht0)
          (Real.rpow_nonneg hm t) (Real.rpow_nonneg ha (1 - t))

end AnalyticHelpers

/-! ### 2. Moment Bounds for $|\mathrm{Cl}_K[\ell]|^r$ -/

section MomentBounds

universe u v

/-- **Uniform moment bound for $\ell$-torsion in ideal class groups**:
for any base number field `k`, ambient field `Ω / k`, `d ≥ 2`, `ℓ ≥ 2`, family `F` equal to
either `NumberField.galoisGroupFamily k Ω d ⊤` or `NumberField.extFamily k Ω d` (with `d` prime),
and any real exponents `r > 0`, `ε > 0`, with `R = ℓ * (d - 1) + 1`, there exists `C > 0` depending
only on `k`, `d`, `ℓ`, `r`, `ε` such that for every subfamily `S ⊆ F` and every `Q ≥ 1`,
$$\sum_{K \in \mathcal{S}(Q)} |\mathrm{Cl}_K[\ell]|^r \le
  C \, Q^{r / 2 + \varepsilon} \left(1 + |\mathcal{S}(Q)|^{1 - r / R}\right).$$ -/
theorem exists_sum_classGroupTorsionCard_rpow_le
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    (F : Set {L : IntermediateField k Ω // FiniteDimensional k L})
    (hF : F = NumberField.galoisGroupFamily k Ω d ⊤ ∨
      (d.Prime ∧ F = NumberField.extFamily k Ω d))
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let R : ℕ := ℓ * (d - 1) + 1
    ∃ C > (0 : ℝ), ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}), S ⊆ F →
      ∀ {Q : ℝ}, 1 ≤ Q →
        (∑ᶠ K ∈ NumberField.dyadicDiscrWindow S Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
          C * Q ^ (r / 2 + ε) *
            (1 + ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) ^ (1 - r / (R : ℝ))) := by
  classical
  intro R
  have hR_ge : 1 ≤ R := by dsimp only [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge
  have hF_ext : F ⊆ NumberField.extFamily k Ω d := by
    rcases hF with rfl | ⟨_, rfl⟩
    · exact NumberField.galoisGroupFamily_subset_extFamily k Ω d ⊤
    · exact Set.Subset.rfl
  let ε₁ : ℝ := min (ε / 4) ((ε / 4) * (R : ℝ) / r)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_le : ε₁ ≤ ε / 4 := min_le_left _ _
  have hε₁_mul : (r / (R : ℝ)) * ε₁ ≤ ε / 4 := by
    have hle : ε₁ ≤ (ε / 4) * (R : ℝ) / r := min_le_right _ _
    calc (r / (R : ℝ)) * ε₁
        ≤ (r / (R : ℝ)) * ((ε / 4) * (R : ℝ) / r) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 4 := by field_simp [hR_pos.ne', hr.ne']
  let η : ℝ := min (1 / 4) (ε / (4 * max 1 (r - (R : ℝ))))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨C_p, hC_p, hAHQ⟩ := exists_ncard_highTorsionSet_le k Ω hd hℓ F hF hε₁_pos
  let D : ℕ := d * Module.finrank ℚ k
  obtain ⟨C_Lan, hC_Lan, hLan_all⟩ := exists_classGroupTorsionCard_le_discr_rpow D hη_pos
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_log_rpow_le_mul_rpow_one (η := ε / 4) (by positivity)
  let C_M : ℝ := max 1 (C_Lan * (2 : ℝ) ^ ((1 : ℝ) / 2 + η))
  have hC_M_ge1 : 1 ≤ C_M := le_max_left _ _
  have hC_M_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one hC_M_ge1
  let C_J : ℝ := (Real.log C_M + 1) + ((1 : ℝ) / 2 + η) * C_log
  have hC_J_pos : 0 < C_J := by
    have h1 : 0 ≤ Real.log C_M := Real.log_nonneg hC_M_ge1
    positivity
  let C_case1 : ℝ := C_J * C_p * Real.exp r * C_M ^ (r - (R : ℝ))
  let C_case2 : ℝ := C_J * C_p * Real.exp r
  let C : ℝ := max C_case1 C_case2
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun S hSF {Q} hQ ↦ ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  set W := NumberField.dyadicDiscrWindow S Q
  have hW_fin : W.Finite := NumberField.finite_dyadicDiscrWindow S Q
  let M : ℝ := C_M * Q ^ ((1 : ℝ) / 2 + η)
  have hM_ge1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le hC_M_ge1 (Real.one_le_rpow hQ (by positivity))
  let J : ℕ := ⌊Real.log M⌋₊
  have hLan_W : ∀ K ∈ W, (classGroupTorsionCard K.1 ℓ : ℝ) ≤ M := by
    intro K hK
    obtain ⟨hKS, _, hle2Q⟩ := NumberField.mem_dyadicDiscrWindow_iff.mp hK
    have _ : IsScalarTower ℚ k K.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have hfinK : Module.finrank ℚ K.1 = D := by
      rw [← Module.finrank_mul_finrank ℚ k K.1,
        NumberField.mem_extFamily_iff.mp (hF_ext (hSF hKS)), mul_comm]
    have h1 := (hLan_all K.1 ℓ hfinK).1.trans (hLan_all K.1 ℓ hfinK).2
    have h2 : |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + η) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2 + η) * Q ^ ((1 : ℝ) / 2 + η) := by
      rw [← Real.mul_rpow (by positivity) hQ_pos.le]
      exact Real.rpow_le_rpow (abs_nonneg _) hle2Q (by positivity)
    calc (classGroupTorsionCard K.1 ℓ : ℝ)
        ≤ C_Lan * ((2 : ℝ) ^ ((1 : ℝ) / 2 + η) * Q ^ ((1 : ℝ) / 2 + η)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC_Lan.le)
      _ = (C_Lan * (2 : ℝ) ^ ((1 : ℝ) / 2 + η)) * Q ^ ((1 : ℝ) / 2 + η) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let shellIdx : {L : IntermediateField k Ω // FiniteDimensional k L} → ℕ :=
    fun K ↦ ⌊Real.log (classGroupTorsionCard K.1 ℓ : ℝ)⌋₊
  have hmaps : ∀ K ∈ hW_fin.toFinset, shellIdx K ∈ Finset.range (J + 1) := by
    intro K hK
    have hKW : K ∈ W := hW_fin.mem_toFinset.mp hK
    have h1 : (1 : ℝ) ≤ (classGroupTorsionCard K.1 ℓ : ℝ) := by
      exact_mod_cast one_le_classGroupTorsionCard K.1 ℓ
    have hlog_le : Real.log (classGroupTorsionCard K.1 ℓ : ℝ) ≤ Real.log M :=
      Real.log_le_log (by linarith) (hLan_W K hKW)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hlog_le))
  have hJ_bound : ((J + 1 : ℕ) : ℝ) ≤ C_J * Q ^ (ε / 4) := by
    have hJ_le : (J : ℝ) ≤ Real.log M := Nat.floor_le (Real.log_nonneg hM_ge1)
    have hlogM : Real.log M = Real.log C_M + ((1 : ℝ) / 2 + η) * Real.log Q := by
      dsimp only [M]
      rw [Real.log_mul hC_M_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne', Real.log_rpow hQ_pos]
    have hlogQ : Real.log Q ≤ C_log * Q ^ (ε / 4) := hlog_bd hQ
    have h1_Q : (1 : ℝ) ≤ Q ^ (ε / 4) := Real.one_le_rpow hQ (by positivity)
    calc ((J + 1 : ℕ) : ℝ)
        = (J : ℝ) + 1 := by push_cast; ring
      _ ≤ (Real.log C_M + 1) + ((1 : ℝ) / 2 + η) * Real.log Q := by linarith
      _ ≤ (Real.log C_M + 1) * Q ^ (ε / 4) +
            ((1 : ℝ) / 2 + η) * (C_log * Q ^ (ε / 4)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlogQ (by positivity))
          have hnn : 0 ≤ Real.log C_M + 1 := by linarith [Real.log_nonneg hC_M_ge1]
          simpa using mul_le_mul_of_nonneg_left h1_Q hnn
      _ = C_J * Q ^ (ε / 4) := by dsimp only [C_J]; ring
  have hshell_sum :
      (∑ᶠ K ∈ W, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
        ∑ j ∈ Finset.range (J + 1),
          ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
            (Real.exp r * Real.exp ((j : ℝ) * r)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hW_fin,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfib_sub :
        (hW_fin.toFinset.filter (fun K ↦ shellIdx K = j) : Set _) ⊆
          torsionShell S ℓ Q (Real.exp (j : ℝ)) := by
      intro K hK
      have hK' := Finset.mem_filter.mp (Finset.mem_coe.mp hK)
      have hKW : K ∈ W := hW_fin.mem_toFinset.mp hK'.1
      have h1 : (1 : ℝ) ≤ (classGroupTorsionCard K.1 ℓ : ℝ) := by
        exact_mod_cast one_le_classGroupTorsionCard K.1 ℓ
      have hlog_nn : 0 ≤ Real.log (classGroupTorsionCard K.1 ℓ : ℝ) := Real.log_nonneg h1
      have hj_le : (j : ℝ) ≤ Real.log (classGroupTorsionCard K.1 ℓ : ℝ) := by
        rw [← hK'.2]; exact Nat.floor_le hlog_nn
      have hj_lt : Real.log (classGroupTorsionCard K.1 ℓ : ℝ) < (j : ℝ) + 1 := by
        rw [← hK'.2]; exact Nat.lt_floor_add_one _
      refine mem_torsionShell_iff.mpr ⟨hKW, ?_, ?_⟩
      · calc Real.exp (j : ℝ)
            ≤ Real.exp (Real.log (classGroupTorsionCard K.1 ℓ : ℝ)) := Real.exp_le_exp.mpr hj_le
          _ = (classGroupTorsionCard K.1 ℓ : ℝ) := Real.exp_log (by linarith)
      · calc (classGroupTorsionCard K.1 ℓ : ℝ)
            = Real.exp (Real.log (classGroupTorsionCard K.1 ℓ : ℝ)) :=
              (Real.exp_log (by linarith)).symm
          _ < Real.exp ((j : ℝ) + 1) := Real.exp_lt_exp.mpr hj_lt
          _ = Real.exp 1 * Real.exp (j : ℝ) := by rw [Real.exp_add]; ring
    have hcard_fib :
        ((hW_fin.toFinset.filter (fun K ↦ shellIdx K = j)).card : ℝ) ≤
          ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) := by
      have h1 : (hW_fin.toFinset.filter (fun K ↦ shellIdx K = j)).card ≤
          (torsionShell S ℓ Q (Real.exp (j : ℝ))).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hfib_sub (finite_torsionShell S ℓ Q (Real.exp (j : ℝ)))
      exact_mod_cast h1.trans (ncard_torsionShell_le_ncard_highTorsionSet S ℓ Q (Real.exp (j : ℝ)))
    calc (∑ K ∈ hW_fin.toFinset.filter (fun K ↦ shellIdx K = j),
            (classGroupTorsionCard K.1 ℓ : ℝ) ^ r)
        ≤ ∑ _K ∈ hW_fin.toFinset.filter (fun K ↦ shellIdx K = j),
            (Real.exp r * Real.exp ((j : ℝ) * r)) := by
          refine Finset.sum_le_sum fun K hK ↦ ?_
          have hsh := (mem_torsionShell_iff.mp (hfib_sub (Finset.mem_coe.mpr hK))).2.2
          calc (classGroupTorsionCard K.1 ℓ : ℝ) ^ r
              ≤ (Real.exp 1 * Real.exp (j : ℝ)) ^ r :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hsh.le hr.le
            _ = (Real.exp 1) ^ r * (Real.exp (j : ℝ)) ^ r :=
                Real.mul_rpow (Real.exp_pos 1).le (Real.exp_pos _).le
            _ = Real.exp r * Real.exp ((j : ℝ) * r) := by
                rw [← Real.exp_mul, one_mul, ← Real.exp_mul]
      _ = ((hW_fin.toFinset.filter (fun K ↦ shellIdx K = j)).card : ℝ) *
            (Real.exp r * Real.exp ((j : ℝ) * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
            (Real.exp r * Real.exp ((j : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right hcard_fib (by positivity)
  by_cases hRr : (R : ℝ) ≤ r
  · have hη_rR : η * (r - (R : ℝ)) ≤ ε / 4 := by
      have h1 : η ≤ ε / (4 * max 1 (r - (R : ℝ))) := min_le_right _ _
      have h2 : r - (R : ℝ) ≤ max 1 (r - (R : ℝ)) := le_max_right _ _
      calc η * (r - (R : ℝ))
          ≤ (ε / (4 * max 1 (r - (R : ℝ)))) * max 1 (r - (R : ℝ)) :=
            mul_le_mul h1 h2 (by linarith) (by positivity)
        _ = ε / 4 := by
            have hmax_pos : 0 < max 1 (r - (R : ℝ)) := lt_of_lt_of_le one_pos (le_max_left _ _)
            field_simp [hmax_pos.ne']
    have hshell_j : ∀ j ∈ Finset.range (J + 1),
        ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
            (Real.exp r * Real.exp ((j : ℝ) * r)) ≤
          C_p * Real.exp r * C_M ^ (r - (R : ℝ)) * Q ^ (r / 2 + ε / 2) := by
      intro j hj
      have hj_le_J : (j : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg j)
      have hexp_le_M : Real.exp (j : ℝ) ≤ M := by
        calc Real.exp (j : ℝ)
            ≤ Real.exp (J : ℝ) := Real.exp_le_exp.mpr hj_le_J
          _ ≤ Real.exp (Real.log M) := Real.exp_le_exp.mpr (Nat.floor_le (Real.log_nonneg hM_ge1))
          _ = M := Real.exp_log (lt_of_lt_of_le zero_lt_one hM_ge1)
      have hA_j : ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) ≤
          C_p * (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) :=
        (hAHQ S hSF hQ hexp_ge1).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_p.le)
      have hratio : Real.exp ((j : ℝ) * r) / (Real.exp (j : ℝ)) ^ R =
          (Real.exp (j : ℝ)) ^ (r - (R : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_mul]
        congr 1; ring
      have hM_rpow : (Real.exp (j : ℝ)) ^ (r - (R : ℝ)) ≤
          C_M ^ (r - (R : ℝ)) * Q ^ (((1 : ℝ) / 2 + η) * (r - (R : ℝ))) := by
        calc (Real.exp (j : ℝ)) ^ (r - (R : ℝ))
            ≤ M ^ (r - (R : ℝ)) :=
              Real.rpow_le_rpow (Real.exp_pos _).le hexp_le_M (by linarith)
          _ = C_M ^ (r - (R : ℝ)) * (Q ^ ((1 : ℝ) / 2 + η)) ^ (r - (R : ℝ)) :=
              Real.mul_rpow hC_M_pos.le (by positivity)
          _ = C_M ^ (r - (R : ℝ)) * Q ^ (((1 : ℝ) / 2 + η) * (r - (R : ℝ))) := by
              rw [← Real.rpow_mul hQ_pos.le]
      have hQ_comb :
          Q ^ ((R : ℝ) / 2 + ε₁) * Q ^ (((1 : ℝ) / 2 + η) * (r - (R : ℝ))) ≤
            Q ^ (r / 2 + ε / 2) := by
        rw [← Real.rpow_add hQ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
      calc ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
              (Real.exp r * Real.exp ((j : ℝ) * r))
          ≤ (C_p * (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R)) *
              (Real.exp r * Real.exp ((j : ℝ) * r)) :=
            mul_le_mul_of_nonneg_right hA_j (by positivity)
        _ = C_p * Real.exp r * Q ^ ((R : ℝ) / 2 + ε₁) *
              (Real.exp ((j : ℝ) * r) / (Real.exp (j : ℝ)) ^ R) := by ring
        _ = C_p * Real.exp r * Q ^ ((R : ℝ) / 2 + ε₁) * (Real.exp (j : ℝ)) ^ (r - (R : ℝ)) := by
            rw [hratio]
        _ ≤ C_p * Real.exp r * Q ^ ((R : ℝ) / 2 + ε₁) *
              (C_M ^ (r - (R : ℝ)) * Q ^ (((1 : ℝ) / 2 + η) * (r - (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hM_rpow (by positivity)
        _ = C_p * Real.exp r * C_M ^ (r - (R : ℝ)) *
              (Q ^ ((R : ℝ) / 2 + ε₁) * Q ^ (((1 : ℝ) / 2 + η) * (r - (R : ℝ)))) := by ring
        _ ≤ C_p * Real.exp r * C_M ^ (r - (R : ℝ)) * Q ^ (r / 2 + ε / 2) :=
            mul_le_mul_of_nonneg_left hQ_comb (by positivity)
    have h1_le_br : (1 : ℝ) ≤ 1 + (W.ncard : ℝ) ^ (1 - r / (R : ℝ)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hQ_eps : Q ^ (r / 2 + ε / 2 + ε / 4) ≤ Q ^ (r / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    calc (∑ᶠ K ∈ W, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r)
        ≤ ∑ _j ∈ Finset.range (J + 1),
            (C_p * Real.exp r * C_M ^ (r - (R : ℝ)) * Q ^ (r / 2 + ε / 2)) :=
          hshell_sum.trans (Finset.sum_le_sum hshell_j)
      _ = ((J + 1 : ℕ) : ℝ) * (C_p * Real.exp r * C_M ^ (r - (R : ℝ)) * Q ^ (r / 2 + ε / 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (C_J * Q ^ (ε / 4)) *
            (C_p * Real.exp r * C_M ^ (r - (R : ℝ)) * Q ^ (r / 2 + ε / 2)) :=
          mul_le_mul_of_nonneg_right hJ_bound (by positivity)
      _ = C_case1 * (Q ^ (r / 2 + ε / 2) * Q ^ (ε / 4)) := by dsimp only [C_case1]; ring
      _ = C_case1 * Q ^ (r / 2 + ε / 2 + ε / 4) := by rw [← Real.rpow_add hQ_pos]
      _ ≤ C * Q ^ (r / 2 + ε) :=
          mul_le_mul (le_max_left _ _) hQ_eps (by positivity) hC_pos.le
      _ ≤ C * Q ^ (r / 2 + ε) * (1 + (W.ncard : ℝ) ^ (1 - r / (R : ℝ))) := by
          simpa using mul_le_mul_of_nonneg_left h1_le_br (by positivity)
  · have hrR_lt : r < (R : ℝ) := lt_of_not_ge hRr
    let t : ℝ := r / (R : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hR_pos).mpr hrR_lt.le
    have hshell_j : ∀ j ∈ Finset.range (J + 1),
        ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
            (Real.exp r * Real.exp ((j : ℝ) * r)) ≤
          C_p * Real.exp r * Q ^ (r / 2 + ε / 4) * (W.ncard : ℝ) ^ (1 - t) := by
      intro j _
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg j)
      have hA_j := hAHQ S hSF hQ hexp_ge1
      have hmin :
          min (W.ncard : ℝ) (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) ≤
            (W.ncard : ℝ) ^ (1 - t) *
              (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) ^ t :=
        min_le_rpow_mul_rpow (Nat.cast_nonneg _) (by positivity) ht0 ht1
      have hcancel :
          (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) ^ t * Real.exp ((j : ℝ) * r) =
            Q ^ (r / 2 + t * ε₁) := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
          ← Real.exp_nat_mul, ← Real.exp_mul]
        have hexp_eq : (R : ℝ) * (j : ℝ) * t = (j : ℝ) * r := by
          dsimp only [t]; field_simp [hR_pos.ne']
        have hQ_exp : ((R : ℝ) / 2 + ε₁) * t = r / 2 + t * ε₁ := by
          dsimp only [t]; field_simp [hR_pos.ne']
        rw [hexp_eq, hQ_exp, div_mul_cancel₀ _ (Real.exp_pos _).ne']
      have hQ_mono : Q ^ (r / 2 + t * ε₁) ≤ Q ^ (r / 2 + ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le hQ (by linarith [hε₁_mul])
      calc ((highTorsionSet S ℓ Q (Real.exp (j : ℝ))).ncard : ℝ) *
              (Real.exp r * Real.exp ((j : ℝ) * r))
          ≤ (C_p * ((W.ncard : ℝ) ^ (1 - t) *
              (Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) ^ t)) *
              (Real.exp r * Real.exp ((j : ℝ) * r)) :=
            mul_le_mul_of_nonneg_right
              (hA_j.trans (mul_le_mul_of_nonneg_left hmin hC_p.le)) (by positivity)
        _ = C_p * Real.exp r *
              ((Q ^ ((R : ℝ) / 2 + ε₁) / (Real.exp (j : ℝ)) ^ R) ^ t * Real.exp ((j : ℝ) * r)) *
              (W.ncard : ℝ) ^ (1 - t) := by ring
        _ = C_p * Real.exp r * Q ^ (r / 2 + t * ε₁) * (W.ncard : ℝ) ^ (1 - t) := by
            rw [hcancel]
        _ ≤ C_p * Real.exp r * Q ^ (r / 2 + ε / 4) * (W.ncard : ℝ) ^ (1 - t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_mono (by positivity))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hQ_eps : Q ^ (r / 2 + ε / 4 + ε / 4) ≤ Q ^ (r / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    have hW_le : (W.ncard : ℝ) ^ (1 - t) ≤ 1 + (W.ncard : ℝ) ^ (1 - t) := by linarith
    calc (∑ᶠ K ∈ W, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r)
        ≤ ∑ _j ∈ Finset.range (J + 1),
            (C_p * Real.exp r * Q ^ (r / 2 + ε / 4) * (W.ncard : ℝ) ^ (1 - t)) :=
          hshell_sum.trans (Finset.sum_le_sum hshell_j)
      _ = ((J + 1 : ℕ) : ℝ) *
            (C_p * Real.exp r * Q ^ (r / 2 + ε / 4) * (W.ncard : ℝ) ^ (1 - t)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (C_J * Q ^ (ε / 4)) *
            (C_p * Real.exp r * Q ^ (r / 2 + ε / 4) * (W.ncard : ℝ) ^ (1 - t)) :=
          mul_le_mul_of_nonneg_right hJ_bound (by positivity)
      _ = C_case2 * (Q ^ (r / 2 + ε / 4) * Q ^ (ε / 4)) * (W.ncard : ℝ) ^ (1 - t) := by
          dsimp only [C_case2]; ring
      _ = C_case2 * Q ^ (r / 2 + ε / 4 + ε / 4) * (W.ncard : ℝ) ^ (1 - t) := by
          rw [← Real.rpow_add hQ_pos]
      _ ≤ C * Q ^ (r / 2 + ε) * (1 + (W.ncard : ℝ) ^ (1 - t)) :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hQ_eps (by positivity) hC_pos.le)
            hW_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

/-- Symmetric-group specialization of `exists_sum_classGroupTorsionCard_rpow_le` to
`NumberField.galoisGroupFamily k Ω n ⊤` for `n ≥ 2`. -/
theorem exists_sum_classGroupTorsionCard_rpow_le_symmetric
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let R : ℕ := ℓ * (n - 1) + 1
    ∃ C > (0 : ℝ),
      ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}),
        S ⊆ NumberField.galoisGroupFamily k Ω n ⊤ →
        ∀ {Q : ℝ}, 1 ≤ Q →
          (∑ᶠ K ∈ NumberField.dyadicDiscrWindow S Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
            C * Q ^ (r / 2 + ε) *
              (1 + ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) ^ (1 - r / (R : ℝ))) :=
  exists_sum_classGroupTorsionCard_rpow_le k Ω hn hℓ
    (NumberField.galoisGroupFamily k Ω n ⊤) (Or.inl rfl) hr hε

/-- Prime-degree specialization of `exists_sum_classGroupTorsionCard_rpow_le` to
`NumberField.extFamily k Ω p` for prime `p`. -/
theorem exists_sum_classGroupTorsionCard_rpow_le_prime_degree
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let R : ℕ := ℓ * (p - 1) + 1
    ∃ C > (0 : ℝ),
      ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}),
        S ⊆ NumberField.extFamily k Ω p →
        ∀ {Q : ℝ}, 1 ≤ Q →
          (∑ᶠ K ∈ NumberField.dyadicDiscrWindow S Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
            C * Q ^ (r / 2 + ε) *
              (1 + ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) ^ (1 - r / (R : ℝ))) :=
  exists_sum_classGroupTorsionCard_rpow_le k Ω hp.two_le hℓ
    (NumberField.extFamily k Ω p) (Or.inr ⟨hp, rfl⟩) hr hε

/-- **High-moment bound independent of the window cardinality**: when `r ≥ ℓ * (d - 1) + 1`,
every subfamily `S ⊆ F` satisfies
$$\sum_{K \in \mathcal{S}(Q)} |\mathrm{Cl}_K[\ell]|^r \le C \, Q^{r / 2 + \varepsilon}$$
for all `Q ≥ 1`. -/
theorem exists_sum_classGroupTorsionCard_rpow_le_of_ge
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    (F : Set {L : IntermediateField k Ω // FiniteDimensional k L})
    (hF : F = NumberField.galoisGroupFamily k Ω d ⊤ ∨
      (d.Prime ∧ F = NumberField.extFamily k Ω d))
    {r ε : ℝ} (hr : ((ℓ * (d - 1) + 1 : ℕ) : ℝ) ≤ r) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}), S ⊆ F →
      ∀ {Q : ℝ}, 1 ≤ Q →
        (∑ᶠ K ∈ NumberField.dyadicDiscrWindow S Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
          C * Q ^ (r / 2 + ε) := by
  let R : ℕ := ℓ * (d - 1) + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp only [R]; positivity
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
  obtain ⟨C₀, hC₀, hmain⟩ := exists_sum_classGroupTorsionCard_rpow_le k Ω hd hℓ F hF hr_pos hε
  refine ⟨2 * C₀, by positivity, fun S hSF {Q} hQ ↦ ?_⟩
  have hexp_nonpos : 1 - r / (R : ℝ) ≤ 0 := by
    have h1 : (1 : ℝ) ≤ r / (R : ℝ) := (one_le_div hR_pos).mpr hr
    linarith
  have hpow_le1 : ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) ^ (1 - r / (R : ℝ)) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (NumberField.dyadicDiscrWindow S Q).ncard with h0 | hpos
    · rw [h0, Nat.cast_zero]
      rcases eq_or_ne (1 - r / (R : ℝ)) 0 with hzero | hne
      · rw [hzero, Real.rpow_zero]
      · rw [Real.zero_rpow hne]; exact zero_le_one
    · have h1 : (1 : ℝ) ≤ ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) := by
        exact_mod_cast hpos
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp_nonpos
  calc (∑ᶠ K ∈ NumberField.dyadicDiscrWindow S Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r)
      ≤ C₀ * Q ^ (r / 2 + ε) *
          (1 + ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) ^ (1 - r / (R : ℝ))) :=
        hmain S hSF hQ
    _ ≤ C₀ * Q ^ (r / 2 + ε) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * C₀ * Q ^ (r / 2 + ε) := by ring

/-- Full-family specialization (`S = F`) of `exists_sum_classGroupTorsionCard_rpow_le_of_ge`. -/
theorem exists_sum_classGroupTorsionCard_rpow_le_full_of_ge
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    (F : Set {L : IntermediateField k Ω // FiniteDimensional k L})
    (hF : F = NumberField.galoisGroupFamily k Ω d ⊤ ∨
      (d.Prime ∧ F = NumberField.extFamily k Ω d))
    {r ε : ℝ} (hr : ((ℓ * (d - 1) + 1 : ℕ) : ℝ) ≤ r) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      (∑ᶠ K ∈ NumberField.dyadicDiscrWindow F Q, (classGroupTorsionCard K.1 ℓ : ℝ) ^ r) ≤
        C * Q ^ (r / 2 + ε) := by
  obtain ⟨C, hC, hbd⟩ := exists_sum_classGroupTorsionCard_rpow_le_of_ge k Ω hd hℓ F hF hr hε
  exact ⟨C, hC, fun hQ ↦ hbd F Set.Subset.rfl hQ⟩

/-- **First moment of $\ell$-torsion over all quadratic extensions of $\mathbb{Q}$**:
for every ambient field `Ω / ℚ`, integer `ℓ ≥ 2`, and `ε > 0`, there exists `C > 0` such that
$$\sum_{K \in \mathscr{F}_{\mathbb{Q}}^2(Q)} |\mathrm{Cl}_K[\ell]| \le
  C \, Q^{3 / 2 - 1 / (\ell + 1) + \varepsilon}$$
for all `Q ≥ 1`. -/
theorem exists_sum_classGroupTorsionCard_quadratic_rat_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      (∑ᶠ K ∈ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) Q,
        (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
        C * Q ^ ((3 : ℝ) / 2 - 1 / ((ℓ : ℝ) + 1) + ε) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_sum_classGroupTorsionCard_rpow_le_prime_degree ℚ Ω Nat.prime_two hℓ
      (r := 1) one_pos hε
  let α : ℝ := 1 - 1 / ((ℓ : ℝ) + 1)
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    have h1 : 1 / ((ℓ : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  refine ⟨C₀ * (1 + (8 : ℝ) ^ α), by positivity, fun {Q} hQ ↦ ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hR_eq : ((ℓ * (2 - 1) + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by
    simp only [Nat.reduceSub, mul_one, Nat.cast_add, Nat.cast_one]
  have hmain := hbd (NumberField.extFamily ℚ Ω 2) Set.Subset.rfl hQ
  simp only [Real.rpow_one, hR_eq] at hmain
  have hcard_le : ((NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) Q).ncard : ℝ) ≤
      8 * Q := by
    linarith [NumberField.ncard_dyadicDiscrWindow_extFamily_rat_two_le Ω (by linarith : 0 ≤ Q)]
  have hpow_le :
      ((NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) Q).ncard : ℝ) ^ α ≤
        (8 : ℝ) ^ α * Q ^ α := by
    rw [← Real.mul_rpow (by positivity) hQ_pos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hα_nn
  have h1_le : (1 : ℝ) ≤ Q ^ α := Real.one_le_rpow hQ hα_nn
  calc (∑ᶠ K ∈ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) Q,
          (classGroupTorsionCard K.1 ℓ : ℝ))
      ≤ C₀ * Q ^ ((1 : ℝ) / 2 + ε) *
          (1 + ((NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) Q).ncard : ℝ) ^ α) :=
        hmain
    _ ≤ C₀ * Q ^ ((1 : ℝ) / 2 + ε) * ((1 + (8 : ℝ) ^ α) * Q ^ α) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C₀ * (1 + (8 : ℝ) ^ α) * (Q ^ ((1 : ℝ) / 2 + ε) * Q ^ α) := by ring
    _ = C₀ * (1 + (8 : ℝ) ^ α) * Q ^ ((3 : ℝ) / 2 - 1 / ((ℓ : ℝ) + 1) + ε) := by
        rw [← Real.rpow_add hQ_pos]
        congr 2; dsimp only [α]; ring

end MomentBounds

/-! ### 3. Concrete Intended-Domain Joint Witness -/

section Witness

/-- Concrete intended-domain joint witness on `k = ℚ`, `Ω = ℂ`, `p = 2`, `ℓ = 2`, `r = 1`, `Q = 4`
via `ℚ(√5) ⊆ ℂ`: the dyadic discriminant window at `Q = 4` is nonempty, the `2`-torsion first
moment over this window is strictly positive, and the quadratic first-moment upper bound holds on
this window. -/
theorem rat_quadratic_moment_joint_witness :
    Nontrivial ℚ ∧
      Nontrivial ℂ ∧
      1 ≤ (NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4).ncard ∧
      1 ≤ (highTorsionSet (NumberField.extFamily ℚ ℂ 2) 2 4 1).ncard ∧
      0 < (∑ᶠ K ∈ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4,
        (classGroupTorsionCard K.1 2 : ℝ)) ∧
      ∃ C > (0 : ℝ),
        (∑ᶠ K ∈ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4,
          (classGroupTorsionCard K.1 2 : ℝ)) ≤
          C * (4 : ℝ) ^ ((3 : ℝ) / 2 - 1 / ((2 : ℝ) + 1) + (1 / 4 : ℝ)) := by
  classical
  obtain ⟨⟨K, -, hK_win, -⟩, -, -⟩ := NumberField.exists_quadratic_complex_family_witnesses
  have hW_fin : (NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4).Finite :=
    NumberField.finite_dyadicDiscrWindow _ 4
  have hA_fin : (highTorsionSet (NumberField.extFamily ℚ ℂ 2) 2 4 1).Finite :=
    finite_highTorsionSet _ 2 4 1
  have hK_high : K ∈ highTorsionSet (NumberField.extFamily ℚ ℂ 2) 2 4 1 :=
    mem_highTorsionSet_iff.mpr ⟨hK_win, by exact_mod_cast one_le_classGroupTorsionCard K.1 2⟩
  have hW_pos : 1 ≤ (NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4).ncard :=
    (Set.ncard_pos hW_fin).mpr ⟨K, hK_win⟩
  have hA_pos : 1 ≤ (highTorsionSet (NumberField.extFamily ℚ ℂ 2) 2 4 1).ncard :=
    (Set.ncard_pos hA_fin).mpr ⟨K, hK_high⟩
  have hsum_pos :
      0 < (∑ᶠ L ∈ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 4,
        (classGroupTorsionCard L.1 2 : ℝ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hW_fin]
    have hK_mem : K ∈ hW_fin.toFinset := hW_fin.mem_toFinset.mpr hK_win
    have hK_le : (classGroupTorsionCard K.1 2 : ℝ) ≤
        ∑ L ∈ hW_fin.toFinset, (classGroupTorsionCard L.1 2 : ℝ) :=
      Finset.single_le_sum (f := fun L : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} ↦
        (classGroupTorsionCard L.1 2 : ℝ)) (fun L _ ↦ Nat.cast_nonneg _) hK_mem
    have h1 : (0 : ℝ) < (classGroupTorsionCard K.1 2 : ℝ) :=
      Nat.cast_pos.mpr (classGroupTorsionCard_pos K.1 2)
    linarith
  obtain ⟨C, hC, hbd⟩ := exists_sum_classGroupTorsionCard_quadratic_rat_le ℂ
    (ℓ := 2) le_rfl (ε := (1 / 4 : ℝ)) (by norm_num)
  exact ⟨inferInstance, inferInstance, hW_pos, hA_pos, hsum_pos, C, hC,
    by simpa using hbd (by norm_num : (1 : ℝ) ≤ 4)⟩

end Witness

end Papers.arxiv_2309_07204
