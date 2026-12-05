module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.LiNodes

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Analytic Continuation, Zero-Free Representation, and Prime-Counting Bounds

This module formalizes the deterministic prime-counting error bound, the Mellin transform of the
modified logarithmic integral, the holomorphic zero-free representation
$\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1/2\}$ with
$\lVert Z(\sigma + i t) \rVert \ll_{\sigma_0} \sqrt{\log(|t| + 2)}$, and stability under finite
prime deletion from the proof of Theorem 1.3 in Broucke--Kouroupis--Perfekt (`arXiv:2301.11782`,
`D12.tex`, lines 134--140, 347, 359--366):

* **Prime-counting bounds and abscissa**: for any sequence $\omega : \mathbb{N} \to \mathbb{R}$
  with $\omega(n) \in (\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2))$, the prime counting
  function satisfies $\lvert \pi_{\mathrm{range}(\omega)}(x) - \mathrm{modLi}(x) \rvert \le 2$ for
  all $x \ge 1$ (`abs_primeCounting_sub_modLi_le_two`), and after removing any finite index set
  $S$, $\pi_{\mathrm{range}(\omega) \setminus \omega(S)}(x) = \mathrm{modLi}(x) + O(1)$
  (`abs_primeCounting_sdiff_sub_modLi_le`, `primeCounting_sdiff_isBigO_one`). Any Beurling prime
  sequence bounded below by $\mathrm{liNode}(n + 1)$ satisfies
  $\sigma_c(\zeta_{\mathrm{range}(\omega)}) \le 1$ (`zetaAbscissa_range_le_one_of_liNode_le`).
* **Mellin transform of `modLi`**: for $\mathrm{Re}(s) > 1$,
  $\exp\bigl(\int_1^\infty u^{-s}\,\mathrm{modLiIntegrand}(u)\,du\bigr) = s / (s - 1)$
  (`cexp_integral_modLiIntegrand_eq`).
* **Analytic continuation and growth of $Z(s)$**: assuming the exponential-sum bound on
  $\sum_{\omega_n \le x} \omega_n^{-i t} - \int_{x_1}^x u^{-i t}\,\mathrm{modLiIntegrand}(u)\,du$,
  we construct $Z = Z_1 + Z_2$ holomorphic on $\{\mathrm{Re}(s) > 1/2\}$ such that
  $\zeta_{\mathrm{range}(\omega)}(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ and
  $\lVert Z(\sigma + i t) \rVert \le C(\sigma_0)\sqrt{\log(|t| + 2)}$ uniformly for
  $\sigma \ge \sigma_0 > 1/2$ (`exists_zeta_expZ_of_expSum_bound`).
* **Finite-prime deletion stability and meromorphic extension consequences**: deleting finitely
  many primes preserves $\sigma_c \le 1$ and the representation $\zeta_P(s) = s e^{Z'(s)} / (s - 1)$
  with the same vertical growth bound (`exists_zeta_sdiff_expZ_of_expZ`), yielding a zero-free
  holomorphic continuation on $\{\mathrm{Re}(s) > 1/2\} \setminus \{1\}$ with a simple pole of
  residue $e^{Z(1)} \ne 0$ at $s = 1$ (`analyticExtension_properties_of_expZ`).

## Main declarations

- `Papers.arxiv_2301_11782.abs_primeCounting_sub_modLi_le_two`,
  `Papers.arxiv_2301_11782.abs_primeCounting_sdiff_sub_modLi_le`,
  `Papers.arxiv_2301_11782.primeCounting_sdiff_isBigO_one`,
  `Papers.arxiv_2301_11782.zetaAbscissa_range_le_one_of_liNode_le`
- `Papers.arxiv_2301_11782.cexp_integral_modLiIntegrand_eq`
- `Papers.arxiv_2301_11782.exists_zeta_expZ_of_expSum_bound`
- `Papers.arxiv_2301_11782.exists_zeta_sdiff_expZ_of_expZ`,
  `Papers.arxiv_2301_11782.analyticExtension_properties_of_expZ`

## Source correspondence

- `D12.tex`, `\label{th: Bohr+RH+LH}`(iii) (`\label{pnt}`,
  lines 136--140) and line 347: `Papers.arxiv_2301_11782.abs_primeCounting_sub_modLi_le_two`,
  `Papers.arxiv_2301_11782.abs_primeCounting_sdiff_sub_modLi_le`,
  `Papers.arxiv_2301_11782.primeCounting_sdiff_isBigO_one`.
- `D12.tex`, `\label{th: Bohr+RH+LH}`(i)--(ii) (`\label{analc}`, lines 134--135) and proof
  property `(a)` (`\label{Z(s)}`, lines 302--309, 359--363):
  `Papers.arxiv_2301_11782.cexp_integral_modLiIntegrand_eq`,
  `Papers.arxiv_2301_11782.exists_zeta_expZ_of_expSum_bound`,
  `Papers.arxiv_2301_11782.analyticExtension_properties_of_expZ`.
- `D12.tex`, finite-prime deletion step (lines 365--366):
  `Papers.arxiv_2301_11782.zetaAbscissa_range_le_one_of_liNode_le`,
  `Papers.arxiv_2301_11782.exists_zeta_sdiff_expZ_of_expZ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Prime Counting Function Bounds and Convergence Abscissa -/

private lemma strictMono_of_mem_Ioo_liNode {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) : StrictMono ω :=
  fun m n hmn ↦
    ((hIoo m).2.trans_le (strictMono_liNode.monotone (by omega : m + 2 ≤ n + 1))).trans (hIoo n).1

private lemma tendsto_of_mem_Ioo_liNode {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) :
    Tendsto ω atTop atTop :=
  tendsto_atTop_mono (fun n ↦ (hIoo n).1.le)
    (tendsto_liNode_atTop.comp (tendsto_add_atTop_nat 1))

private lemma finite_setOf_le_of_tendsto_atTop {ω : ℕ → ℝ} (htend : Tendsto ω atTop atTop)
    (x : ℝ) : {n : ℕ | ω n ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (x + 1)).exists_forall_of_atTop
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  linarith [hN n hge, Set.mem_ofPred_eq.mp hn]

/-- Deterministic prime-counting error bound: if $\omega(n) \in (\mathrm{liNode}(n + 1),
\mathrm{liNode}(n + 2))$ for every $n \in \mathbb{N}$, then
$\lvert \pi_{\mathrm{range}(\omega)}(x) - \mathrm{modLi}(x) \rvert \le 2$ for all $x \ge 1$. -/
theorem abs_primeCounting_sub_modLi_le_two {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) {x : ℝ} (hx : 1 ≤ x) :
    |(primeCounting (Set.range ω) x : ℝ) - modLi x| ≤ 2 := by
  have hstrict := strictMono_of_mem_Ioo_liNode hIoo
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  let k : ℕ := ⌊modLi x⌋₊
  have hk_le : (k : ℝ) ≤ modLi x := Nat.floor_le (modLi_nonneg hx)
  have hk_lt : modLi x < (k : ℝ) + 1 := Nat.lt_floor_add_one (modLi x)
  have hnode_le : liNode k ≤ x := by
    by_contra! hlt
    have hmod := strictMonoOn_modLi hx_pos (liNode_pos k) hlt
    rw [modLi_liNode] at hmod; linarith
  have hx_lt_node : x < liNode (k + 1) := by
    by_contra! hle
    have hmod := strictMonoOn_modLi.monotoneOn (liNode_pos (k + 1)) hx_pos hle
    rw [modLi_liNode, Nat.cast_add, Nat.cast_one] at hmod; linarith
  let A : Set ℕ := {n : ℕ | ω n ≤ x}
  have hsub_hi : A ⊆ (Finset.range k : Set ℕ) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt1 : liNode (n + 1) < x := lt_of_lt_of_le (hIoo n).1 hn
    have hlt' : n + 1 < k + 1 := liNode_lt_liNode.mp (hlt1.trans hx_lt_node)
    omega
  have hsub_lo : (Finset.range (k - 1) : Set ℕ) ⊆ A := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hn
    exact ((hIoo n).2.trans_le (strictMono_liNode.monotone (by omega : n + 2 ≤ k))).le.trans
      hnode_le
  have hfinA : A.Finite := (Finset.range k).finite_toSet.subset hsub_hi
  have hrange_eq : Set.range ω ∩ Set.Iic x = ω '' A := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_image, A, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hyx⟩ ↦ ⟨n, hn.symm ▸ hyx, hn⟩, fun ⟨n, hnx, hn⟩ ↦ ⟨⟨n, hn⟩, hn ▸ hnx⟩⟩
  have hcard_eq : primeCounting (Set.range ω) x = A.ncard := by
    rw [primeCounting_apply, hrange_eq, Set.ncard_image_of_injective A hstrict.injective]
  have hcard_le : primeCounting (Set.range ω) x ≤ k := by
    rw [hcard_eq]
    exact (Set.ncard_le_ncard hsub_hi (Finset.range k).finite_toSet).trans_eq
      (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hlo_le : k - 1 ≤ primeCounting (Set.range ω) x := by
    rw [hcard_eq]
    exact (by rw [Set.ncard_coe_finset, Finset.card_range] :
      k - 1 = (Finset.range (k - 1) : Set ℕ).ncard).trans_le (Set.ncard_le_ncard hsub_lo hfinA)
  have hcard_le_real : (primeCounting (Set.range ω) x : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcard_le
  have hlo_real : (k : ℝ) - 1 ≤ (primeCounting (Set.range ω) x : ℝ) := by
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ (primeCounting (Set.range ω) x : ℝ) := Nat.cast_le.mpr hlo_le
    by_cases hk0 : k = 0
    · rw [hk0, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) (primeCounting (Set.range ω) x)]
    · rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one] at h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Deterministic prime-counting error bound after deleting finitely many primes $\omega(S)$:
for $x \ge 1$,
$\lvert \pi_{\mathrm{range}(\omega) \setminus \omega(S)}(x) - \mathrm{modLi}(x) \rvert
\le 2 + \lvert S \rvert$. -/
theorem abs_primeCounting_sdiff_sub_modLi_le {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) (S : Finset ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    |(primeCounting (Set.range ω \ ω '' (S : Set ℕ)) x : ℝ) - modLi x| ≤ 2 + (S.card : ℝ) := by
  let P : Set ℝ := Set.range ω
  let Q : Set ℝ := ω '' (S : Set ℕ)
  have hfinP : (P ∩ Set.Iic x).Finite := by
    refine ((finite_setOf_le_of_tendsto_atTop (tendsto_of_mem_Ioo_liNode hIoo) x).image ω).subset ?_
    rintro y ⟨⟨n, rfl⟩, hyx⟩
    exact ⟨n, hyx, rfl⟩
  have hfinQ : Q.Finite := S.finite_toSet.image ω
  have hle1 : primeCounting (P \ Q) x ≤ primeCounting P x := by
    rw [primeCounting_apply, primeCounting_apply]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset) hfinP
  have hle2 : primeCounting P x ≤ primeCounting (P \ Q) x + S.card := by
    rw [primeCounting_apply, primeCounting_apply]
    have hsub : P ∩ Set.Iic x ⊆ ((P \ Q) ∩ Set.Iic x) ∪ Q := fun y ⟨hyP, hyx⟩ ↦ by
      by_cases hyQ : y ∈ Q
      · exact Or.inr hyQ
      · exact Or.inl ⟨⟨hyP, hyQ⟩, hyx⟩
    have hfin_lhs : ((P \ Q) ∩ Set.Iic x).Finite :=
      hfinP.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    calc (P ∩ Set.Iic x).ncard
        ≤ (((P \ Q) ∩ Set.Iic x) ∪ Q).ncard := Set.ncard_le_ncard hsub (hfin_lhs.union hfinQ)
      _ ≤ ((P \ Q) ∩ Set.Iic x).ncard + Q.ncard := Set.ncard_union_le _ _
      _ ≤ ((P \ Q) ∩ Set.Iic x).ncard + S.card := by
          gcongr
          exact (Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
  have hle1_r : (primeCounting (P \ Q) x : ℝ) ≤ (primeCounting P x : ℝ) := Nat.cast_le.mpr hle1
  have hle2_r : (primeCounting P x : ℝ) ≤ (primeCounting (P \ Q) x : ℝ) + (S.card : ℝ) := by
    exact_mod_cast hle2
  have hbase := abs_le.mp (abs_primeCounting_sub_modLi_le_two hIoo hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic prime-counting error bound $\pi_{\mathrm{range}(\omega) \setminus \omega(S)}(x)
- \mathrm{modLi}(x) = O(1)$ as $x \to +\infty$. -/
theorem primeCounting_sdiff_isBigO_one {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) (S : Finset ℕ) :
    (fun x : ℝ ↦ (primeCounting (Set.range ω \ ω '' (S : Set ℕ)) x : ℝ) - modLi x)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 + (S.card : ℝ), eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using
    abs_primeCounting_sdiff_sub_modLi_le hIoo S hx

/-- Any Beurling prime sequence $\omega$ bounded below by $\mathrm{liNode}(n + 1)$ has Beurling
zeta convergence abscissa $\sigma_c(\zeta_{\mathrm{range}(\omega)}) \le 1$. -/
theorem zetaAbscissa_range_le_one_of_liNode_le {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) :
    zetaAbscissa (Set.range ω) ≤ 1 := by
  rw [zetaAbscissa_def]
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  obtain ⟨σ, h1σ, hσx⟩ := EReal.exists_between_coe_real hx
  have hσ1 : 1 < σ := EReal.coe_lt_coe_iff.mp h1σ
  have hsum_seq : Summable (fun n : ℕ ↦ (ω n) ^ (-σ)) :=
    (summable_liNode_succ_rpow_neg hσ1).of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (hω.pos n).le _)
      (fun n ↦ Real.rpow_le_rpow_of_nonpos (liNode_pos (n + 1)) (hlow n) (by linarith))
  have hsum_P : Summable (fun p : Set.range ω ↦ (p.1 : ℝ) ^ (-σ)) :=
    (Equiv.ofInjective ω hω.strictMono.injective).summable_iff.mp hsum_seq
  exact (sInf_le (Set.mem_image_of_mem _
    (summable_integers_rpow_of_summable_primes hω.isPrimeSet_range.one_lt (by linarith)
      hsum_P))).trans hσx.le

/-! ### 2. Mellin Transform of the Modified Logarithmic Integral -/

private lemma ofReal_pos_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ((x : ℝ) : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

private lemma hasDerivAt_ofReal_cpow_neg_exp {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ((u : ℝ) : ℂ) ^ (-w))
      (-(Real.log u : ℂ) * ((u : ℝ) : ℂ) ^ (-z)) z := by
  have heq : (fun w : ℂ ↦ ((u : ℝ) : ℂ) ^ (-w)) =
      fun w : ℂ ↦ Complex.exp (-(Real.log u : ℂ) * w) := by
    ext w; rw [ofReal_pos_cpow_eq_cexp hu (-w)]; congr 1; ring
  rw [heq]
  have h1 : HasDerivAt (fun w : ℂ ↦ -(Real.log u : ℂ) * w) (-(Real.log u : ℂ) * 1) z :=
    (hasDerivAt_id' z).const_mul _
  refine h1.cexp.congr_deriv ?_
  rw [ofReal_pos_cpow_eq_cexp hu (-z), show (Real.log u : ℂ) * (-z) = -(Real.log u : ℂ) * z by ring]
  ring

private lemma hasDerivAt_ofReal_cpow_neg_base {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (-z)) (-z * ((u : ℝ) : ℂ) ^ (-(z + 1))) u := by
  have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) (((u : ℝ) : ℂ)⁻¹) u := by
    simpa only [Complex.ofReal_inv] using (Real.hasDerivAt_log hu.ne').ofReal_comp
  have hexp := (hlog.mul_const (-z)).cexp
  have hev : (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (-z)) =ᶠ[𝓝 u]
      fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * (-z)) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact ofReal_pos_cpow_eq_cexp ht (-z)
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← ofReal_pos_cpow_eq_cexp hu (-z), ← Complex.cpow_neg_one ((u : ℝ) : ℂ)]
  have hu0 : ((u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  calc ((u : ℝ) : ℂ) ^ (-z) * (((u : ℝ) : ℂ) ^ (-1 : ℂ) * (-z))
      = -z * (((u : ℝ) : ℂ) ^ (-z) * ((u : ℝ) : ℂ) ^ (-1 : ℂ)) := by ring
    _ = -z * ((u : ℝ) : ℂ) ^ (-z + -1) := by rw [← Complex.cpow_add _ _ hu0]
    _ = -z * ((u : ℝ) : ℂ) ^ (-(z + 1)) := by congr 2; ring

private lemma continuousOn_ofReal_cpow_const (z : ℂ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ z) (Set.Ioi 0) := fun u hu ↦
  (Complex.continuousAt_ofReal_cpow_const u z (Or.inr (Set.mem_Ioi.mp hu).ne')).continuousWithinAt

private lemma integrableOn_cpow_mul_modLiIntegrand {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ))
      (Set.Ioi 1) :=
    ((continuousOn_ofReal_cpow_const (-s)).mono (Set.Ioi_subset_Ioi zero_le_one)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_modLiIntegrand.mono (Set.Ioi_subset_Ioi zero_le_one)))
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : 1 < u := hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re, Complex.norm_real,
    Real.norm_of_nonneg (modLiIntegrand_pos hu0).le]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (modLiIntegrand_le_one hu1.le)

private lemma hasDerivAt_integral_modLiIntegrand {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ u in Set.Ioi (1 : ℝ), ((u : ℝ) : ℂ) ^ (-w) * (modLiIntegrand u : ℂ))
      (1 / s - 1 / (s - 1)) s := by
  let δ : ℝ := (s.re - 1) / 2
  let σ₁ : ℝ := (s.re + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have hre_ball : ∀ w ∈ Metric.ball s δ, σ₁ < w.re := fun w hw ↦ by
    have hdist : ‖s - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
    have hre : s.re - w.re ≤ ‖s - w‖ := by
      simpa only [Complex.sub_re] using Complex.re_le_norm (s - w)
    dsimp [δ, σ₁] at hdist ⊢; linarith
  let F : ℂ → ℝ → ℂ := fun w u ↦ ((u : ℝ) : ℂ) ^ (-w) * (modLiIntegrand u : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w u ↦ -(Real.log u : ℂ) * ((u : ℝ) : ℂ) ^ (-w) * (modLiIntegrand u : ℂ)
  have hF'_eq : ∀ w : ℂ, ∀ u ∈ Set.Ioi (1 : ℝ),
      F' w u = -((u : ℝ) : ℂ) ^ (-w) + ((u : ℝ) : ℂ) ^ (-(w + 1)) := fun w u hu ↦ by
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hlog_ne : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hu1).ne'
    have hu0_c : ((u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hmod : (Real.log u : ℂ) * (modLiIntegrand u : ℂ) = 1 - ((u : ℝ) : ℂ)⁻¹ := by
      rw [modLiIntegrand_of_ne_one hu1.ne']; push_cast; field_simp [hlog_ne]
    have hmul_inv : ((u : ℝ) : ℂ) ^ (-w) * ((u : ℝ) : ℂ)⁻¹ = ((u : ℝ) : ℂ) ^ (-(w + 1)) := by
      rw [← Complex.cpow_neg_one ((u : ℝ) : ℂ), ← Complex.cpow_add _ _ hu0_c]; congr 1; ring
    dsimp [F']
    calc -(Real.log u : ℂ) * ((u : ℝ) : ℂ) ^ (-w) * (modLiIntegrand u : ℂ)
        = -(((u : ℝ) : ℂ) ^ (-w) * ((Real.log u : ℂ) * (modLiIntegrand u : ℂ))) := by ring
      _ = -((u : ℝ) : ℂ) ^ (-w) + ((u : ℝ) : ℂ) ^ (-w) * ((u : ℝ) : ℂ)⁻¹ := by rw [hmod]; ring
      _ = -((u : ℝ) : ℂ) ^ (-w) + ((u : ℝ) : ℂ) ^ (-(w + 1)) := by rw [hmul_inv]
  have hF_meas : ∀ᶠ w in 𝓝 s, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with w hw
    exact (integrableOn_cpow_mul_modLiIntegrand (hσ₁.trans (hre_ball w hw))).aestronglyMeasurable
  have hint_neg : IntegrableOn (fun u : ℝ ↦ -((u : ℝ) : ℂ) ^ (-s)) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).neg
  have hint_shift : IntegrableOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hF'_int : IntegrableOn (F' s) (Set.Ioi 1) :=
    (hint_neg.add hint_shift).congr_fun (fun u hu ↦ (hF'_eq s u hu).symm) measurableSet_Ioi
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioi 1), ∀ w ∈ Metric.ball s δ, ‖F' w u‖ ≤ u ^ (-σ₁) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hlog_ne : (Real.log u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hu1).ne'
    have hmod : (Real.log u : ℂ) * (modLiIntegrand u : ℂ) = ((1 - u⁻¹ : ℝ) : ℂ) := by
      rw [modLiIntegrand_of_ne_one hu1.ne']; push_cast; field_simp [hlog_ne]
    have hF'_alt : F' w u = -(((u : ℝ) : ℂ) ^ (-w) * ((1 - u⁻¹ : ℝ) : ℂ)) := by
      dsimp [F']; rw [← hmod]; ring
    rw [hF'_alt, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu1.le))]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (by linarith [inv_pos.mpr hu0])).trans
      (Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [hre_ball w hw]))
  have hdiff : ∀ᵐ u ∂volume.restrict (Set.Ioi 1), ∀ w ∈ Metric.ball s δ,
      HasDerivAt (F · u) (F' w u) w :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu w _ ↦
      (hasDerivAt_ofReal_cpow_neg_exp (zero_lt_one.trans hu) w).mul_const (modLiIntegrand u : ℂ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hδ)
    hF_meas (integrableOn_cpow_mul_modLiIntegrand hs) hF'_int.aestronglyMeasurable hbound
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ₁ < -1) zero_lt_one) hdiff).2
  refine hmain.congr_deriv ?_
  rw [setIntegral_congr_fun measurableSet_Ioi (hF'_eq s), integral_add hint_neg hint_shift,
    integral_neg, integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one,
    integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  have h1s : 1 - s ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
  simp only [Complex.ofReal_one, Complex.one_cpow,
    show -s + 1 = 1 - s by ring, show -(s + 1) + 1 = -s by ring]
  field_simp [hs0, hs1, h1s]; ring

/-- Mellin transform identity for the modified logarithmic integral: for every $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 1$,
$\exp\bigl(\int_1^\infty u^{-s}\,\mathrm{modLiIntegrand}(u)\,du\bigr) = s / (s - 1)$. -/
theorem cexp_integral_modLiIntegrand_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∫ u in Set.Ioi (1 : ℝ), ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) =
      s / (s - 1) := by
  let L : ℂ → ℂ := fun w ↦ ∫ u in Set.Ioi (1 : ℝ), ((u : ℝ) : ℂ) ^ (-w) * (modLiIntegrand u : ℂ)
  let g : ℂ → ℂ := fun w ↦ ((w - 1) / w) * Complex.exp (L w)
  let U : Set ℂ := {w : ℂ | 1 < w.re}
  have hg_deriv : ∀ w ∈ U, HasDerivAt g 0 w := fun w hw ↦ by
    have hw_re : 1 < w.re := hw
    have hw0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hw1 : w - 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
    have hrat : HasDerivAt (fun z : ℂ ↦ (z - 1) / z) (1 / w ^ 2) w := by
      refine (((hasDerivAt_id' w).sub_const 1).fun_div (hasDerivAt_id' w) hw0).congr_deriv ?_
      field_simp [hw0]; ring
    refine (hrat.fun_mul (hasDerivAt_integral_modLiIntegrand hw_re).cexp).congr_deriv ?_
    field_simp [hw0, hw1]; ring
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change 1 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 1 < x.re := hx
    have hy' : 1 < y.re := hy
    have hpos : 0 < a * (x.re - 1) + b * (y.re - 1) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [show b = 1 by linarith]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (by linarith)) (mul_nonneg hb (by linarith))
    linarith
  have hg_const : ∀ w ∈ U, g s = g w := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_conv.isPreconnected
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv) hs hw
  have htend_L : Tendsto (fun σ : ℝ ↦ L (σ : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun σ : ℝ ↦ (σ - 1)⁻¹) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
    have hσ_c : 1 < ((σ : ℂ)).re := by simpa using hσ
    calc ‖L (σ : ℂ)‖
        ≤ ∫ u in Set.Ioi (1 : ℝ), ‖((u : ℝ) : ℂ) ^ (-(σ : ℂ)) * (modLiIntegrand u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) := by
          refine setIntegral_mono_on (integrableOn_cpow_mul_modLiIntegrand hσ_c).norm
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) measurableSet_Ioi
            fun u hu ↦ ?_
          have hu1 : 1 < u := hu
          have hu0 : 0 < u := zero_lt_one.trans hu1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re, Complex.ofReal_re,
            Complex.norm_real, Real.norm_of_nonneg (modLiIntegrand_pos hu0).le]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (modLiIntegrand_le_one hu1.le)
      _ = (σ - 1)⁻¹ := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one, Real.one_rpow,
            show -σ + 1 = -(σ - 1) by ring, div_neg, neg_div, neg_neg, one_div]
  have htend_rat : Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) / (σ : ℂ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun σ : ℝ ↦ ((σ : ℂ))⁻¹) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun σ : ℝ ↦ σ⁻¹)
        ((eventually_gt_atTop (0 : ℝ)).mono fun σ hσ ↦ by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le])
        tendsto_inv_atTop_zero
    have hsub := tendsto_const_nhds (x := (1 : ℂ)).sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun σ hσ ↦ ?_)
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσ0]
  have htend_g : Tendsto (fun σ : ℝ ↦ g (σ : ℂ)) atTop (𝓝 1) := by
    have hmul := htend_rat.mul ((Complex.continuous_exp.tendsto 0).comp htend_L)
    rw [Complex.exp_zero, mul_one] at hmul; exact hmul
  have htend_const : Tendsto (fun σ : ℝ ↦ g (σ : ℂ)) atTop (𝓝 (g s)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun σ hσ ↦
      hg_const (σ : ℂ) (by simpa [U] using hσ))
  have hgs : g s = 1 := tendsto_nhds_unique htend_const htend_g
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  dsimp [g, L] at hgs
  calc Complex.exp (L s)
      = (s / (s - 1)) * (((s - 1) / s) * Complex.exp (L s)) := by field_simp [hs0, hs1]
    _ = s / (s - 1) := by rw [hgs, mul_one]

/-! ### 3. Partial Summation and Holomorphic Continuation $Z = Z_1 + Z_2$ -/

private noncomputable def zetaLogRem₁ (ω : ℕ → ℝ) (s : ℂ) : ℂ :=
  s * ∫ x in Set.Ioi (1 : ℝ),
    ((x : ℝ) : ℂ) ^ (-(s + 1)) * (((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ)

private noncomputable def zetaLogRem₂ (ω : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (-Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s))

private lemma tsum_indicator_le_eq_primeCounting {ω : ℕ → ℝ} (hstrict : StrictMono ω)
    (htend : Tendsto ω atTop atTop) (u : ℝ) :
    (∑' n : ℕ, if ω n ≤ u then (1 : ℂ) else 0) = ((primeCounting (Set.range ω) u : ℕ) : ℂ) := by
  classical
  have hfin := finite_setOf_le_of_tendsto_atTop htend u
  let F : Finset ℕ := hfin.toFinset
  have htsum : (∑' n : ℕ, if ω n ≤ u then (1 : ℂ) else 0) = (F.card : ℂ) := by
    rw [tsum_eq_sum (s := F) (fun n hn ↦ by
      have hnot : ¬ ω n ≤ u := fun hle ↦ hn (hfin.mem_toFinset.mpr hle)
      simp [hnot])]
    have hsum : ∑ n ∈ F, (if ω n ≤ u then (1 : ℂ) else 0) = ∑ _ ∈ F, (1 : ℂ) :=
      Finset.sum_congr rfl fun n hn ↦ by have hle : ω n ≤ u := hfin.mem_toFinset.mp hn; simp [hle]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrange : Set.range ω ∩ Set.Iic u = ω '' (F : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_image, Finset.mem_coe, F,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨n, hn⟩, hyu⟩ ↦ ⟨n, hn.symm ▸ hyu, hn⟩, fun ⟨n, hnu, hn⟩ ↦ ⟨⟨n, hn⟩, hn ▸ hnu⟩⟩
  rw [htsum, primeCounting_apply, hrange, Set.ncard_image_of_injective _ hstrict.injective,
    Set.ncard_coe_finset]

private lemma measurable_tsum_indicator_le {ω : ℕ → ℝ} (htend : Tendsto ω atTop atTop)
    (c : ℕ → ℂ) :
    Measurable (fun u : ℝ ↦ ∑' n : ℕ, if ω n ≤ u then c n else 0) := by
  let f : ℕ → ℝ → ℂ := fun N u ↦ ∑ n ∈ Finset.range N, if ω n ≤ u then c n else 0
  have hf_meas : ∀ N : ℕ, Measurable (f N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦
      Measurable.ite (isClosed_Ici (a := ω n)).measurableSet measurable_const measurable_const
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun u ↦ ?_)
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp htend (u + 1)).exists_forall_of_atTop
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN ↦ ?_)
  change (∑' n : ℕ, if ω n ≤ u then c n else 0) = ∑ n ∈ Finset.range N, if ω n ≤ u then c n else 0
  exact tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
    have hge : N₀ ≤ n := hN.trans (not_lt.mp (by simpa [Finset.mem_range] using hn))
    have hnot : ¬ ω n ≤ u := not_le.mpr (by linarith [hN₀ n hge])
    simp [hnot]

private lemma norm_ofReal_primeCounting_sub_modLi_le {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) {x : ℝ} (hx : 1 ≤ x) :
    ‖(((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ)‖ ≤ 2 := by
  have heq : (((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ) =
      ((((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact abs_primeCounting_sub_modLi_le_two hIoo hx

private lemma partialSummation_step {ω : ℕ → ℝ} (hstrict : StrictMono ω)
    (htend : Tendsto ω atTop atTop) {a X : ℝ} (ha : 0 < a) (haω : a < ω 0) (haX : a ≤ X)
    (c : ℕ → ℂ) (z : ℂ) :
    z * ∫ u in a..X, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (∑' n : ℕ, if ω n ≤ u then c n else 0) =
      (∑' n : ℕ, if ω n ≤ X then c n * ((ω n : ℝ) : ℂ) ^ (-z) else 0) -
        ((X : ℝ) : ℂ) ^ (-z) * (∑' n : ℕ, if ω n ≤ X then c n else 0) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (X + 1)).exists_forall_of_atTop
  have hA_fin : ∀ u : ℝ, u ≤ X →
      (∑' n : ℕ, if ω n ≤ u then c n else 0) =
        ∑ n ∈ Finset.range N, if ω n ≤ u then c n else 0 := fun u huX ↦
    tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      have hge : N ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      simp [not_le.mpr (by linarith [hN n hge] : u < ω n)]
  have hsum_fin : (∑' n : ℕ, if ω n ≤ X then c n * ((ω n : ℝ) : ℂ) ^ (-z) else 0) =
      ∑ n ∈ Finset.range N, if ω n ≤ X then c n * ((ω n : ℝ) : ℂ) ^ (-z) else 0 :=
    tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      have hge : N ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      simp [not_le.mpr (by linarith [hN n hge] : X < ω n)]
  have hterm : ∀ n : ℕ,
      IntervalIntegrable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
        volume a X ∧
      z * ∫ u in a..X, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0) =
        (if ω n ≤ X then c n * ((ω n : ℝ) : ℂ) ^ (-z) else 0) -
          ((X : ℝ) : ℂ) ^ (-z) * (if ω n ≤ X then c n else 0) := fun n ↦ by
    by_cases hle : ω n ≤ X
    · have ha_lt : a < ω n := haω.trans_le (hstrict.monotone (Nat.zero_le n))
      have hω_pos : 0 < ω n := ha.trans ha_lt
      have hae_zero : ∀ᵐ u ∂volume, u ∈ Set.uIoc a (ω n) →
          ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0) = 0 := by
        have hne : ∀ᵐ u : ℝ ∂volume, u ≠ ω n := by rw [ae_iff]; simp
        filter_upwards [hne] with u hu hmem
        rw [Set.uIoc_of_le ha_lt.le] at hmem
        simp [not_le.mpr (lt_of_le_of_ne hmem.2 hu)]
      have hint1 : IntervalIntegrable
          (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
          volume a (ω n) :=
        intervalIntegrable_const.congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_zero.mono fun u hu hmem ↦ (hu hmem).symm))
      have hval1 :
          ∫ u in a..ω n, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0) = 0 := by
        rw [intervalIntegral.integral_congr_ae hae_zero, intervalIntegral.integral_zero]
      have hcont2 : ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * c n)
          (Set.uIcc (ω n) X) :=
        ((continuousOn_ofReal_cpow_const (-(z + 1))).mono fun u hu ↦ by
          rw [Set.uIcc_of_le hle] at hu; exact Set.mem_Ioi.mpr (hω_pos.trans_le hu.1)).mul
          continuousOn_const
      have hcongr2 : Set.EqOn
          (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
          (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * c n) (Set.uIcc (ω n) X) := fun u hu ↦ by
        rw [Set.uIcc_of_le hle] at hu; simp [hu.1]
      have hint2 : IntervalIntegrable
          (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
          volume (ω n) X :=
        hcont2.intervalIntegrable.congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr
            (ae_of_all _ fun u hu ↦ (hcongr2 (Set.Ioc_subset_Icc_self hu)).symm))
      have hftc : ∫ u in ω n..X, z * ((u : ℝ) : ℂ) ^ (-(z + 1)) =
          ((ω n : ℝ) : ℂ) ^ (-z) - ((X : ℝ) : ℂ) ^ (-z) := by
        have hderiv : ∀ u ∈ Set.uIcc (ω n) X,
            HasDerivAt (fun t : ℝ ↦ -((t : ℝ) : ℂ) ^ (-z))
              (z * ((u : ℝ) : ℂ) ^ (-(z + 1))) u := fun u hu ↦ by
          rw [Set.uIcc_of_le hle] at hu
          exact (hasDerivAt_ofReal_cpow_neg_base (hω_pos.trans_le hu.1) z).fun_neg.congr_deriv
            (by ring)
        have hint_z : IntervalIntegrable (fun u : ℝ ↦ z * ((u : ℝ) : ℂ) ^ (-(z + 1)))
            volume (ω n) X :=
          (continuousOn_const.mul ((continuousOn_ofReal_cpow_const (-(z + 1))).mono fun u hu ↦ by
            rw [Set.uIcc_of_le hle] at hu
            exact Set.mem_Ioi.mpr (hω_pos.trans_le hu.1))).intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_z]; ring
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, zero_add,
        intervalIntegral.integral_congr hcongr2, intervalIntegral.integral_mul_const, ← mul_assoc,
        ← intervalIntegral.integral_const_mul, hftc, ite_eq_left hle, ite_eq_left hle]; ring
    · have hzero : Set.EqOn
          (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
          (fun _ ↦ (0 : ℂ)) (Set.uIcc a X) := fun u hu ↦ by
        rw [Set.uIcc_of_le haX] at hu
        have hnot : ¬ ω n ≤ u := fun h ↦ hle (h.trans hu.2)
        simp [hnot]
      refine ⟨intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (ae_of_all _ fun u hu ↦ (hzero (Set.Ioc_subset_Icc_self hu)).symm)), ?_⟩
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero,
        ite_eq_right hle, ite_eq_right hle, mul_zero, sub_self]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(z + 1)) * (∑' n : ℕ, if ω n ≤ u then c n else 0))
      (fun u : ℝ ↦ ∑ n ∈ Finset.range N, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (if ω n ≤ u then c n else 0))
      (Set.uIcc a X) := fun u hu ↦ by
    dsimp only; rw [Set.uIcc_of_le haX] at hu; rw [hA_fin u hu.2, Finset.mul_sum]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum (fun n _ ↦ (hterm n).1), Finset.mul_sum,
    hsum_fin, hA_fin X le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ (hterm n).2

private lemma partialSummation_continuous {a X : ℝ} (ha : 0 < a) (haX : a ≤ X) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioi 0)) (z : ℂ) :
    z * ∫ u in a..X, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (∫ v in a..u, f v) =
      (∫ u in a..X, ((u : ℝ) : ℂ) ^ (-z) * f u) - ((X : ℝ) : ℂ) ^ (-z) * (∫ v in a..X, f v) := by
  have huIcc_sub : Set.uIcc a X ⊆ Set.Ioi 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le haX] at hu; exact Set.mem_Ioi.mpr (ha.trans_le hu.1)
  have hu_deriv : ∀ u ∈ Set.uIcc a X,
      HasDerivAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (-z)) (-z * ((u : ℝ) : ℂ) ^ (-(z + 1))) u :=
    fun u hu ↦ hasDerivAt_ofReal_cpow_neg_base (huIcc_sub hu) z
  have hv_deriv : ∀ u ∈ Set.uIcc a X, HasDerivAt (fun t : ℝ ↦ ∫ v in a..t, f v) (f u) u :=
    fun u hu ↦ by
      have hu_pos : 0 < u := huIcc_sub hu
      have hint : IntervalIntegrable f volume a u :=
        (hf.mono fun v hv ↦ by
          rw [Set.mem_uIcc] at hv
          rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Set.mem_Ioi.mpr (ha.trans_le h1)
          · exact Set.mem_Ioi.mpr (hu_pos.trans_le h1)).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right hint
        (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu_pos)
        (hf.continuousAt (Ioi_mem_nhds hu_pos))
  have hu'_int : IntervalIntegrable (fun u : ℝ ↦ -z * ((u : ℝ) : ℂ) ^ (-(z + 1))) volume a X :=
    (continuousOn_const.mul
      ((continuousOn_ofReal_cpow_const (-(z + 1))).mono huIcc_sub)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int
    (hf.mono huIcc_sub).intervalIntegrable
  rw [intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  have hneg : (∫ u in a..X, (-z * ((u : ℝ) : ℂ) ^ (-(z + 1))) * (∫ v in a..u, f v)) =
      -(z * ∫ u in a..X, ((u : ℝ) : ℂ) ^ (-(z + 1)) * (∫ v in a..u, f v)) := by
    simp_rw [neg_mul, mul_assoc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hneg] at hibp
  linear_combination -hibp

private lemma integrableOn_zetaLogRem₁_integrand {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ (-(s + 1)) *
        (((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ))
      (Set.Ioi 1) := by
  have hpc_meas : Measurable (fun x : ℝ ↦ ((primeCounting (Set.range ω) x : ℕ) : ℂ)) := by
    rw [show (fun x : ℝ ↦ ((primeCounting (Set.range ω) x : ℕ) : ℂ)) =
        fun x : ℝ ↦ ∑' n : ℕ, if ω n ≤ x then (1 : ℂ) else 0 from
      funext fun x ↦ (tsum_indicator_le_eq_primeCounting
        (strictMono_of_mem_Ioo_liNode hIoo) (tendsto_of_mem_Ioo_liNode hIoo) x).symm]
    exact measurable_tsum_indicator_le (tendsto_of_mem_Ioo_liNode hIoo) (fun _ ↦ 1)
  have hmod_meas : AEStronglyMeasurable (fun x : ℝ ↦ (modLi x : ℂ))
      (volume.restrict (Set.Ioi 1)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_modLi.mono (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable
      measurableSet_Ioi
  have hpow : AEStronglyMeasurable (fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi 1)) :=
    ((continuousOn_ofReal_cpow_const (-(s + 1))).mono
      (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  have hdiff : AEStronglyMeasurable
      (fun x : ℝ ↦ (((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ))
      (volume.restrict (Set.Ioi 1)) :=
    (hpc_meas.aestronglyMeasurable.sub hmod_meas).congr (ae_of_all _ fun x ↦ by simp [Pi.sub_apply])
  have hmaj : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul 2
  refine hmaj.mono' (hpow.mul hdiff) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, neg_re, Complex.add_re, Complex.one_re,
    mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_ofReal_primeCounting_sub_modLi_le hIoo hx1.le)
    (Real.rpow_nonneg hx0.le _)

private lemma differentiableOn_zetaLogRem₁ {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) :
    DifferentiableOn ℂ (zetaLogRem₁ ω) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_re : 0 < s.re := hs
  let δ : ℝ := s.re / 2
  have hδ : 0 < δ := half_pos hs_re
  have hre_ball : ∀ w ∈ Metric.ball s δ, δ < w.re := fun w hw ↦ by
    have hdist : ‖s - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw
    have hre : s.re - w.re ≤ ‖s - w‖ := by
      simpa only [Complex.sub_re] using Complex.re_le_norm (s - w)
    dsimp [δ] at hdist ⊢; linarith
  let R : ℝ → ℂ := fun x ↦ (((primeCounting (Set.range ω) x : ℕ) : ℝ) - modLi x : ℂ)
  let F : ℂ → ℝ → ℂ := fun w x ↦ ((x : ℝ) : ℂ) ^ (-(w + 1)) * R x
  let F' : ℂ → ℝ → ℂ := fun w x ↦ -(Real.log x : ℂ) * ((x : ℝ) : ℂ) ^ (-(w + 1)) * R x
  have hF_meas : ∀ᶠ w in 𝓝 s, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with w hw
    exact (integrableOn_zetaLogRem₁_integrand hIoo (hδ.trans (hre_ball w hw))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Set.Ioi 1)) := by
    have hlog : AEStronglyMeasurable (fun x : ℝ ↦ -(Real.log x : ℂ))
        (volume.restrict (Set.Ioi 1)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun x hx ↦
          (zero_lt_one.trans (Set.mem_Ioi.mp hx)).ne')).neg.aestronglyMeasurable measurableSet_Ioi
    exact (hlog.mul (integrableOn_zetaLogRem₁_integrand hIoo hs_re).aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ by dsimp [F', R]; ring)
  let α : ℝ := δ / 2
  have hα : 0 < α := half_pos hδ
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioi 1), ∀ w ∈ Metric.ball s δ,
      ‖F' w x‖ ≤ (2 / α) * x ^ (-(α + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlog_le : Real.log x ≤ (1 / α) * x ^ α := by
      have h1 : Real.log (x ^ α) ≤ x ^ α := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 α)]
      rw [Real.log_rpow hx0] at h1
      calc Real.log x = (1 / α) * (α * Real.log x) := by field_simp [hα.ne']
        _ ≤ (1 / α) * x ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hR : ‖R x‖ ≤ 2 := norm_ofReal_primeCounting_sub_modLi_le hIoo hx1.le
    have hpow : x ^ (-(w.re + 1)) ≤ x ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hre_ball w hw])
    rw [show F' w x = -(Real.log x : ℂ) * ((x : ℝ) : ℂ) ^ (-(w + 1)) * R x from rfl,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, neg_re, Complex.add_re, Complex.one_re]
    calc Real.log x * x ^ (-(w.re + 1)) * ‖R x‖
        ≤ ((1 / α) * x ^ α) * x ^ (-(δ + 1)) * 2 := by gcongr
      _ = (2 / α) * (x ^ α * x ^ (-(δ + 1))) := by ring
      _ = (2 / α) * x ^ (α + -(δ + 1)) := by rw [← Real.rpow_add hx0]
      _ = (2 / α) * x ^ (-(α + 1)) := by congr 2; dsimp [α]; ring
  have hdiff : ∀ᵐ x ∂volume.restrict (Set.Ioi 1), ∀ w ∈ Metric.ball s δ,
      HasDerivAt (F · x) (F' w x) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w _
    have h1 : HasDerivAt (fun z : ℂ ↦ ((x : ℝ) : ℂ) ^ (-(z + 1)))
        (-(Real.log x : ℂ) * ((x : ℝ) : ℂ) ^ (-(w + 1))) w := by
      refine ((hasDerivAt_ofReal_cpow_neg_exp (zero_lt_one.trans hx) (w + 1)).comp w
        ((hasDerivAt_id' w).add_const 1)).congr_deriv ?_
      ring
    exact h1.mul_const (R x)
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hδ)
    hF_meas (integrableOn_zetaLogRem₁_integrand hIoo hs_re) hF'_meas hbound
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) zero_lt_one).const_mul (2 / α))
    hdiff).2
  exact ((differentiableAt_id).mul hint_deriv.differentiableAt).differentiableWithinAt

private lemma tendsto_tsum_indicator_le {ω : ℕ → ℝ} (hstrict : StrictMono ω)
    (htend : Tendsto ω atTop atTop) {g : ℕ → ℂ} (hg : Summable g) :
    Tendsto (fun X : ℝ ↦ ∑' n : ℕ, if ω n ≤ X then g n else 0) atTop (𝓝 (∑' n : ℕ, g n)) := by
  classical
  let S : ℝ → Finset ℕ := fun X ↦ (finite_setOf_le_of_tendsto_atTop htend X).toFinset
  have hS_tend : Tendsto S atTop atTop := tendsto_atTop_atTop.mpr fun F ↦
    ⟨ω (F.sup id), fun X hX n hn ↦ (finite_setOf_le_of_tendsto_atTop htend X).mem_toFinset.mpr
      ((hstrict.monotone (Finset.le_sup (f := id) hn)).trans hX)⟩
  refine (hg.hasSum.comp hS_tend).congr fun X ↦ ?_
  dsimp only [Function.comp_def]; symm
  rw [tsum_eq_sum (s := S X) (fun n hn ↦ by
    have hnot : ¬ ω n ≤ X := fun hle ↦
      hn ((finite_setOf_le_of_tendsto_atTop htend X).mem_toFinset.mpr hle)
    simp [hnot])]
  exact Finset.sum_congr rfl fun n hn ↦ by
    have hle : ω n ≤ X := (finite_setOf_le_of_tendsto_atTop htend X).mem_toFinset.mp hn
    simp [hle]

private lemma partialSummation_primeCounting_sub_modLi {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) {s : ℂ} (hs : 0 < s.re)
    {X : ℝ} (hX : 1 ≤ X) :
    s * ∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-(s + 1)) *
        (((primeCounting (Set.range ω) u : ℕ) : ℝ) - modLi u : ℂ) =
      (∑' n : ℕ, if ω n ≤ X then ((ω n : ℝ) : ℂ) ^ (-s) else 0) -
        (∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) -
        ((X : ℝ) : ℂ) ^ (-s) * (((primeCounting (Set.range ω) X : ℕ) : ℝ) - modLi X : ℂ) := by
  have hstrict := strictMono_of_mem_Ioo_liNode hIoo
  have htend := tendsto_of_mem_Ioo_liNode hIoo
  have h1ω : 1 < ω 0 := (one_lt_liNode_succ 0).trans (hIoo 0).1
  have hA := partialSummation_step hstrict htend zero_lt_one h1ω hX (fun _ ↦ 1) s
  simp_rw [one_mul, tsum_indicator_le_eq_primeCounting hstrict htend] at hA
  have hB := partialSummation_continuous zero_lt_one hX
    (f := fun v : ℝ ↦ (modLiIntegrand v : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand) s
  have hF_eq : ∀ u : ℝ, (∫ v in (1 : ℝ)..u, (modLiIntegrand v : ℂ)) = (modLi u : ℂ) := fun u ↦ by
    rw [intervalIntegral.integral_ofReal, ← modLi_eq_integral_modLiIntegrand]
  simp_rw [hF_eq] at hB
  have hintB : IntervalIntegrable
      (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1)) * (modLi u : ℂ)) volume 1 X :=
    (((continuousOn_ofReal_cpow_const (-(s + 1))).mul
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLi)).mono fun u hu ↦ by
      rw [Set.uIcc_of_le hX] at hu
      exact Set.mem_Ioi.mpr (zero_lt_one.trans_le hu.1)).intervalIntegrable
  have hintDiff : IntervalIntegrable
      (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1)) *
        (((primeCounting (Set.range ω) u : ℕ) : ℝ) - modLi u : ℂ)) volume 1 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
      ((integrableOn_zetaLogRem₁_integrand hIoo hs).mono_set Set.Ioc_subset_Ioi_self)
  have hintA : IntervalIntegrable
      (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1)) * ((primeCounting (Set.range ω) u : ℕ) : ℂ))
      volume 1 X :=
    (hintDiff.add hintB).congr_ae (ae_of_all _ fun u ↦ by push_cast; ring)
  have hsub_int : ∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-(s + 1)) *
        (((primeCounting (Set.range ω) u : ℕ) : ℝ) - modLi u : ℂ) =
      (∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-(s + 1)) *
        ((primeCounting (Set.range ω) u : ℕ) : ℂ)) -
      (∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-(s + 1)) * (modLi u : ℂ)) := by
    have heq : (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1)) *
          (((primeCounting (Set.range ω) u : ℕ) : ℝ) - modLi u : ℂ)) =
        fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(s + 1)) * ((primeCounting (Set.range ω) u : ℕ) : ℂ) -
          ((u : ℝ) : ℂ) ^ (-(s + 1)) * (modLi u : ℂ) := by ext u; push_cast; ring
    rw [heq, intervalIntegral.integral_sub hintA hintB]
  rw [hsub_int, mul_sub, hA, hB]; push_cast; ring

private lemma zetaLogRem₁_eq_sub_of_one_lt_re {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2)) {s : ℂ} (hs : 1 < s.re) :
    zetaLogRem₁ ω s =
      (∑' n : ℕ, ((ω n : ℝ) : ℂ) ^ (-s)) -
        ∫ u in Set.Ioi (1 : ℝ), ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ) := by
  have htend_lhs := (intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_zetaLogRem₁_integrand hIoo (by linarith)) tendsto_id).const_mul s
  have hsum_ω : Summable (fun n : ℕ ↦ ((ω n : ℝ) : ℂ) ^ (-s)) :=
    ((summable_liNode_succ_rpow_neg hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ((liNode_pos (n + 1)).trans (hIoo n).1), neg_re]
      exact Real.rpow_le_rpow_of_nonpos (liNode_pos (n + 1)) (hIoo n).1.le (by linarith)).of_norm
  have htend_bdry : Tendsto
      (fun X : ℝ ↦ ((X : ℝ) : ℂ) ^ (-s) *
        (((primeCounting (Set.range ω) X : ℕ) : ℝ) - modLi X : ℂ))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun X : ℝ ↦ 2 * X ^ (-s.re))
      ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ by
        have hX0 : 0 < X := zero_lt_one.trans_le hX
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, neg_re, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (norm_ofReal_primeCounting_sub_modLi_le hIoo hX)
          (Real.rpow_nonneg hX0.le _))
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).const_mul 2)
  have htend_rhs :=
    ((tendsto_tsum_indicator_le (strictMono_of_mem_Ioo_liNode hIoo)
      (tendsto_of_mem_Ioo_liNode hIoo) hsum_ω).sub
      (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_cpow_mul_modLiIntegrand hs)
        tendsto_id)).sub htend_bdry
  rw [sub_zero] at htend_rhs
  exact tendsto_nhds_unique htend_lhs
    (htend_rhs.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦
      (partialSummation_primeCounting_sub_modLi hIoo (by linarith) hX).symm))

private lemma one_le_sqrt_log_add_two_div (t : ℝ) :
    1 ≤ Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2) :=
  (one_le_div (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).mpr
    (Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith [abs_nonneg t])))

private lemma sqrt_div_log_mul_add_le {u t : ℝ} (hu : 1 ≤ u) :
    Real.sqrt (u / Real.log (u + 1)) *
        (Real.sqrt (Real.log (u + 1)) + Real.sqrt (Real.log (|t| + 1))) ≤
      (2 / Real.sqrt (Real.log 2)) * Real.sqrt u * Real.sqrt (Real.log (|t| + 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogu_ge : Real.log 2 ≤ Real.log (u + 1) := Real.log_le_log two_pos (by linarith)
  have hsq2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hsqu_pos : 0 < Real.sqrt (Real.log (u + 1)) := Real.sqrt_pos.mpr (hlog2.trans_le hlogu_ge)
  have h1_le := one_le_sqrt_log_add_two_div t
  have h2_le : Real.sqrt (Real.log (|t| + 1)) / Real.sqrt (Real.log (u + 1)) ≤
      Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2) :=
    div_le_div₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)))
      hsq2_pos (Real.sqrt_le_sqrt hlogu_ge)
  rw [Real.sqrt_div (by linarith : 0 ≤ u), mul_add, div_mul_cancel₀ (Real.sqrt u) hsqu_pos.ne']
  have hsum : 1 + Real.sqrt (Real.log (|t| + 1)) / Real.sqrt (Real.log (u + 1)) ≤
      (2 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2)) := by
    have : 1 + Real.sqrt (Real.log (|t| + 1)) / Real.sqrt (Real.log (u + 1)) ≤
        2 * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) := by linarith
    linarith [show 2 * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) =
      (2 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2)) by ring]
  calc Real.sqrt u + Real.sqrt u / Real.sqrt (Real.log (u + 1)) * Real.sqrt (Real.log (|t| + 1))
      = Real.sqrt u * (1 + Real.sqrt (Real.log (|t| + 1)) / Real.sqrt (Real.log (u + 1))) := by ring
    _ ≤ Real.sqrt u * ((2 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2))) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg u)
    _ = (2 / Real.sqrt (Real.log 2)) * Real.sqrt u * Real.sqrt (Real.log (|t| + 2)) := by ring

private lemma continuousOn_intervalIntegral_of_continuousOn_Ioi {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ ↦ ∫ v in a..u, f v) (Set.Ioi 0) := fun u hu ↦ by
  have hu_pos : 0 < u := hu
  have hint : IntervalIntegrable f volume a u :=
    (hf.mono fun v hv ↦ by
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Set.mem_Ioi.mpr (ha.trans_le h1)
      · exact Set.mem_Ioi.mpr (hu_pos.trans_le h1)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right hint
    (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu_pos)
    (hf.continuousAt (Ioi_mem_nhds hu_pos))).continuousAt.continuousWithinAt

private lemma zetaLogRem₁_eq_of_expSum_bound {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    {σ t M : ℝ} (hσ : 1 / 2 < σ)
    (hE_bound : ∀ u : ℝ, 1 ≤ u →
      ‖(∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
        ∫ v in liNode 1..u, ((v : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand v : ℂ)‖ ≤
        M * u ^ (1 / 2 : ℝ)) :
    let E : ℝ → ℂ := fun u ↦
      (∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
        ∫ v in liNode 1..u, ((v : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand v : ℂ)
    IntegrableOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u) (Set.Ioi (liNode 1)) ∧
    zetaLogRem₁ ω ((σ : ℂ) + (t : ℂ) * I) =
      -(∫ u in (1 : ℝ)..liNode 1,
          ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) * (modLiIntegrand u : ℂ)) +
        (σ : ℂ) * ∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u := by
  intro E
  have hstrict := strictMono_of_mem_Ioo_liNode hIoo
  have htend := tendsto_of_mem_Ioo_liNode hIoo
  have hx₁_gt1 : 1 < liNode 1 := one_lt_liNode_succ 0
  have hx₁_pos : 0 < liNode 1 := liNode_pos 1
  have hσ_pos : 0 < σ := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  let f_t : ℝ → ℂ := fun v ↦ ((v : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand v : ℂ)
  have hf_t_cont : ContinuousOn f_t (Set.Ioi 0) :=
    (continuousOn_ofReal_cpow_const _).mul
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand)
  have hF_t_cont : ContinuousOn (fun u : ℝ ↦ ∫ v in liNode 1..u, f_t v) (Set.Ioi 0) :=
    continuousOn_intervalIntegral_of_continuousOn_Ioi hf_t_cont hx₁_pos
  have hE_int : IntegrableOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u)
      (Set.Ioi (liNode 1)) := by
    have hE_meas : AEStronglyMeasurable E (volume.restrict (Set.Ioi (liNode 1))) :=
      (measurable_tsum_indicator_le htend _).aestronglyMeasurable.sub
        ((hF_t_cont.mono (Set.Ioi_subset_Ioi hx₁_pos.le)).aestronglyMeasurable measurableSet_Ioi)
    have hpow_meas : AEStronglyMeasurable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)))
        (volume.restrict (Set.Ioi (liNode 1))) :=
      ((continuousOn_ofReal_cpow_const _).mono (Set.Ioi_subset_Ioi hx₁_pos.le)).aestronglyMeasurable
        measurableSet_Ioi
    have hmaj : IntegrableOn (fun u : ℝ ↦ M * u ^ (-(σ + 1 / 2))) (Set.Ioi (liNode 1)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1 / 2) < -1) hx₁_pos).const_mul M
    refine hmaj.mono' (hpow_meas.mul hE_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := hx₁_gt1.le.trans (le_of_lt hu)
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re, Complex.add_re,
      Complex.ofReal_re, Complex.one_re]
    calc u ^ (-(σ + 1)) * ‖E u‖
        ≤ u ^ (-(σ + 1)) * (M * u ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hE_bound u hu1) (Real.rpow_nonneg hu0.le _)
      _ = M * (u ^ (-(σ + 1)) * u ^ (1 / 2 : ℝ)) := by ring
      _ = M * u ^ (-(σ + 1 / 2)) := by rw [← Real.rpow_add hu0]; congr 2; ring
  refine ⟨hE_int, ?_⟩
  let c₀ : ℂ := -(∫ u in (1 : ℝ)..liNode 1, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ))
  have hstep : ∀ X : ℝ, liNode 1 ≤ X →
      s * ∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-(s + 1)) *
          (((primeCounting (Set.range ω) u : ℕ) : ℝ) - modLi u : ℂ) =
        c₀ + (σ : ℂ) * (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u) +
          ((X : ℝ) : ℂ) ^ (-(σ : ℂ)) * E X -
          ((X : ℝ) : ℂ) ^ (-s) * (((primeCounting (Set.range ω) X : ℕ) : ℝ) - modLi X : ℂ) := by
    intro X hX
    have hX1 : 1 ≤ X := hx₁_gt1.le.trans hX
    have hpart1 := partialSummation_primeCounting_sub_modLi hIoo (by rw [hs_re]; exact hσ_pos) hX1
    have hA2 := partialSummation_step hstrict htend hx₁_pos (hIoo 0).1 hX
      (fun n ↦ ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I)) (σ : ℂ)
    have hB2 := partialSummation_continuous hx₁_pos hX hf_t_cont (σ : ℂ)
    have hcpow_comb : ∀ u : ℝ, 0 < u →
        ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * ((u : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((u : ℝ) : ℂ) ^ (-s) :=
      fun u hu ↦ by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
        congr 1; simp only [s]; ring
    have hsum_eq : (∑' n : ℕ, if ω n ≤ X then
          ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) * ((ω n : ℝ) : ℂ) ^ (-(σ : ℂ)) else 0) =
        ∑' n : ℕ, if ω n ≤ X then ((ω n : ℝ) : ℂ) ^ (-s) else 0 :=
      tsum_congr fun n ↦ by
        split_ifs
        · exact hcpow_comb (ω n) ((liNode_pos (n + 1)).trans (hIoo n).1)
        · rfl
    have hint_comb : (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-(σ : ℂ)) * f_t u) =
        ∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hX] at hu; dsimp [f_t]
        rw [← mul_assoc, mul_comm (((u : ℝ) : ℂ) ^ (-(σ : ℂ))),
          hcpow_comb u (hx₁_pos.trans_le hu.1)]
    rw [hsum_eq] at hA2; rw [hint_comb] at hB2
    have hcont_s : ContinuousOn
        (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) (Set.Ioi 0) :=
      (continuousOn_ofReal_cpow_const _).mul
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand)
    have hsplit : (∫ u in (1 : ℝ)..X, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) =
        (∫ u in (1 : ℝ)..liNode 1, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) +
          ∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.mono fun u hu ↦ by
          rw [Set.uIcc_of_le hx₁_gt1.le] at hu
          exact Set.mem_Ioi.mpr (zero_lt_one.trans_le hu.1)).intervalIntegrable
        (hcont_s.mono fun u hu ↦ by
          rw [Set.uIcc_of_le hX] at hu
          exact Set.mem_Ioi.mpr (hx₁_pos.trans_le hu.1)).intervalIntegrable).symm
    have hint_F2 : IntervalIntegrable
        (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * (∫ v in liNode 1..u, f_t v))
        volume (liNode 1) X :=
      (((continuousOn_ofReal_cpow_const _).mul hF_t_cont).mono fun u hu ↦ by
        rw [Set.uIcc_of_le hX] at hu
        exact Set.mem_Ioi.mpr (hx₁_pos.trans_le hu.1)).intervalIntegrable
    have hint_E2 : IntervalIntegrable
        (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u) volume (liNode 1) X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
        (hE_int.mono_set Set.Ioc_subset_Ioi_self)
    have hint_A2 : IntervalIntegrable
        (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) *
          (∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0))
        volume (liNode 1) X :=
      (hint_E2.add hint_F2).congr_ae (ae_of_all _ fun u ↦ by dsimp [E, f_t]; ring)
    have hσ_sub : (σ : ℂ) * ∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u =
        (σ : ℂ) * (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) *
          (∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0)) -
        (σ : ℂ) * (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) *
          (∫ v in liNode 1..u, f_t v)) := by
      rw [show (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u) =
          (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) *
            (∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0)) -
          (∫ u in liNode 1..X, ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * (∫ v in liNode 1..u, f_t v)) from
        by simp_rw [E, f_t, mul_sub]; exact intervalIntegral.integral_sub hint_A2 hint_F2, mul_sub]
    rw [hpart1, hσ_sub, hA2, hB2, hsplit]; dsimp only [c₀, E, f_t]; ring
  have htend_lhs := (intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_zetaLogRem₁_integrand hIoo (by rw [hs_re]; exact hσ_pos)) tendsto_id).const_mul s
  have htend_intE :=
    (intervalIntegral_tendsto_integral_Ioi (liNode 1) hE_int tendsto_id).const_mul (σ : ℂ)
  have htend_bE : Tendsto (fun X : ℝ ↦ ((X : ℝ) : ℂ) ^ (-(σ : ℂ)) * E X) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun X : ℝ ↦ M * X ^ (-(σ - 1 / 2)))
      ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ by
        have hX0 : 0 < X := zero_lt_one.trans_le hX
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, neg_re, Complex.ofReal_re]
        calc X ^ (-σ) * ‖E X‖
            ≤ X ^ (-σ) * (M * X ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hE_bound X hX) (Real.rpow_nonneg hX0.le _)
          _ = M * (X ^ (-σ) * X ^ (1 / 2 : ℝ)) := by ring
          _ = M * X ^ (-(σ - 1 / 2)) := by rw [← Real.rpow_add hX0]; congr 2; ring)
      (by simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1 / 2)).const_mul M)
  have htend_bR : Tendsto
      (fun X : ℝ ↦ ((X : ℝ) : ℂ) ^ (-s) *
        (((primeCounting (Set.range ω) X : ℕ) : ℝ) - modLi X : ℂ))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun X : ℝ ↦ 2 * X ^ (-σ))
      ((eventually_ge_atTop (1 : ℝ)).mono fun X hX ↦ by
        have hX0 : 0 < X := zero_lt_one.trans_le hX
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, neg_re, hs_re, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (norm_ofReal_primeCounting_sub_modLi_le hIoo hX)
          (Real.rpow_nonneg hX0.le _))
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hσ_pos).const_mul 2)
  have htend_rhs := (((tendsto_const_nhds (x := c₀)).add htend_intE).add htend_bE).sub htend_bR
  rw [add_zero, sub_zero] at htend_rhs
  exact tendsto_nhds_unique htend_lhs
    (htend_rhs.congr' ((eventually_ge_atTop (liNode 1)).mono fun X hX ↦ (hstep X hX).symm))

private lemma zetaLogRem₁_bound_of_expSum {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    {C : ℝ} (hC : 0 < C)
    (hExp : ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      ‖(∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
        ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ)‖ ≤
        C * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1))))
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C₁ > (0 : ℝ), ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
      ‖zetaLogRem₁ ω ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * Real.sqrt (Real.log (|t| + 2)) := by
  have hx₁_gt1 : 1 < liNode 1 := one_lt_liNode_succ 0
  have hx₁_pos : 0 < liNode 1 := liNode_pos 1
  have hsq2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  let C₁ : ℝ := (1 + (σ₀ / (σ₀ - 1 / 2)) * (2 * C)) / Real.sqrt (Real.log 2)
  have hC₁_pos : 0 < C₁ := by
    have : 0 < σ₀ - 1 / 2 := by linarith
    have : 0 < σ₀ := by linarith
    positivity
  refine ⟨C₁, hC₁_pos, fun σ hσ t ↦ ?_⟩
  have hσ_half : 1 / 2 < σ := hσ₀.trans_le hσ
  have hσ_pos : 0 < σ := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  let E : ℝ → ℂ := fun u ↦
    (∑' n : ℕ, if ω n ≤ u then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
      ∫ v in liNode 1..u, ((v : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand v : ℂ)
  let M : ℝ := (2 * C / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2))
  have hM_nonneg : 0 ≤ M := by positivity
  have hE_bound : ∀ u : ℝ, 1 ≤ u → ‖E u‖ ≤ M * u ^ (1 / 2 : ℝ) := fun u hu ↦ by
    rw [← Real.sqrt_eq_rpow]
    calc ‖E u‖
        ≤ C * (Real.sqrt (u / Real.log (u + 1)) *
            (Real.sqrt (Real.log (u + 1)) + Real.sqrt (Real.log (|t| + 1)))) := by
          simpa only [E, mul_assoc] using hExp u hu t
      _ ≤ C * ((2 / Real.sqrt (Real.log 2)) * Real.sqrt u * Real.sqrt (Real.log (|t| + 2))) :=
          mul_le_mul_of_nonneg_left (sqrt_div_log_mul_add_le hu) hC.le
      _ = M * Real.sqrt u := by dsimp [M]; ring
  obtain ⟨hE_int, hZ1_eq⟩ := zetaLogRem₁_eq_of_expSum_bound hIoo hσ_half hE_bound
  have hterm1 :
      ‖-(∫ u in (1 : ℝ)..liNode 1, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ))‖ ≤ 1 := by
    rw [norm_neg]
    calc ‖∫ u in (1 : ℝ)..liNode 1, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)‖
        ≤ ∫ u in (1 : ℝ)..liNode 1, ‖((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx₁_gt1.le
      _ ≤ ∫ u in (1 : ℝ)..liNode 1, modLiIntegrand u := by
          refine intervalIntegral.integral_mono_on hx₁_gt1.le ?_
            (intervalIntegrable_modLiIntegrand hx₁_pos) fun u hu ↦ ?_
          · exact (((continuousOn_ofReal_cpow_const _).mul
              (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand)).norm.mono
              fun u hu ↦ by
                rw [Set.uIcc_of_le hx₁_gt1.le] at hu
                exact Set.mem_Ioi.mpr (zero_lt_one.trans_le hu.1)).intervalIntegrable
          · have hu0 : 0 < u := zero_lt_one.trans_le hu.1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re, hs_re,
              Complex.norm_real, Real.norm_of_nonneg (modLiIntegrand_pos hu0).le]
            exact mul_le_of_le_one_left (modLiIntegrand_pos hu0).le
              (Real.rpow_le_one_of_one_le_of_nonpos hu.1 (by linarith))
      _ = 1 := by rw [← modLi_eq_integral_modLiIntegrand, modLi_liNode, Nat.cast_one]
  have hterm2 : ‖(σ : ℂ) * ∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖ ≤
      (σ₀ / (σ₀ - 1 / 2)) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have hint_le : ‖∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖ ≤
        M * ((liNode 1) ^ (1 / 2 - σ) / (σ - 1 / 2)) := by
      calc ‖∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖
          ≤ ∫ u in Set.Ioi (liNode 1), ‖((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioi (liNode 1), M * u ^ (-(σ + 1 / 2)) := by
            refine setIntegral_mono_on hE_int.norm
              ((integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1 / 2) < -1) hx₁_pos).const_mul M)
              measurableSet_Ioi fun u hu ↦ ?_
            have hu1 : 1 ≤ u := hx₁_gt1.le.trans (le_of_lt hu)
            have hu0 : 0 < u := zero_lt_one.trans_le hu1
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_re, Complex.add_re,
              Complex.ofReal_re, Complex.one_re]
            calc u ^ (-(σ + 1)) * ‖E u‖
                ≤ u ^ (-(σ + 1)) * (M * u ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hE_bound u hu1) (Real.rpow_nonneg hu0.le _)
              _ = M * (u ^ (-(σ + 1)) * u ^ (1 / 2 : ℝ)) := by ring
              _ = M * u ^ (-(σ + 1 / 2)) := by rw [← Real.rpow_add hu0]; congr 2; ring
        _ = M * ((liNode 1) ^ (1 / 2 - σ) / (σ - 1 / 2)) := by
            rw [integral_const_mul,
              integral_Ioi_rpow_of_lt (by linarith : -(σ + 1 / 2) < -1) hx₁_pos,
              show -(σ + 1 / 2) + 1 = -(σ - 1 / 2) by ring, div_neg, neg_div, neg_neg,
              show -(σ - 1 / 2) = 1 / 2 - σ by ring]
    have hx₁_rpow : (liNode 1) ^ (1 / 2 - σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx₁_gt1.le (by linarith)
    have hfrac_le : σ / (σ - 1 / 2) ≤ σ₀ / (σ₀ - 1 / 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    calc σ * ‖∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖
        ≤ σ * (M * ((liNode 1) ^ (1 / 2 - σ) / (σ - 1 / 2))) :=
          mul_le_mul_of_nonneg_left hint_le hσ_pos.le
      _ = (σ / (σ - 1 / 2)) * (liNode 1) ^ (1 / 2 - σ) * M := by ring
      _ ≤ (σ₀ / (σ₀ - 1 / 2)) * 1 * M := by gcongr
      _ = (σ₀ / (σ₀ - 1 / 2)) * M := by ring
  rw [hZ1_eq]
  calc ‖-(∫ u in (1 : ℝ)..liNode 1, ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)) +
          (σ : ℂ) * ∫ u in Set.Ioi (liNode 1), ((u : ℝ) : ℂ) ^ (-((σ : ℂ) + 1)) * E u‖
      ≤ 1 + (σ₀ / (σ₀ - 1 / 2)) * M := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ ≤ Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2) +
          (σ₀ / (σ₀ - 1 / 2)) * M := by linarith [one_le_sqrt_log_add_two_div t]
    _ = C₁ * Real.sqrt (Real.log (|t| + 2)) := by dsimp [C₁, M]; ring

private lemma norm_cpow_neg_le_two_rpow {p : ℝ} (hp : 2 ≤ p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖((p : ℝ) : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos two_pos hp (by norm_num))

private lemma two_rpow_neg_half_lt_one : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

private lemma one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left; simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]

private lemma norm_neg_log_one_sub_sub_self_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := by
  have h1 := Complex.norm_log_one_add_sub_self_le (z := -z) (by simpa using hz)
  have heq : Complex.log (1 + -z) - -z = -(-Complex.log (1 - z) - z) := by
    rw [← sub_eq_add_neg]; ring
  rwa [heq, norm_neg, norm_neg] at h1

private lemma norm_zetaLogRem₂_term_le {ω : ℕ → ℝ} (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (n : ℕ) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖-Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s)‖ ≤
      ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / 2) * (liNode (n + 1)) ^ (-(2 * σ₀)) := by
  have hω_ge2 : 2 ≤ ω n :=
    (two_lt_liNode_one.le.trans (strictMono_liNode.monotone (Nat.le_add_left 1 n))).trans (hlow n)
  have hω_pos : 0 < ω n := by linarith
  have hnorm_le_r0 := norm_cpow_neg_le_two_rpow hω_ge2 (hσ₀.trans_le hs)
  have hnorm_lt1 : ‖((ω n : ℝ) : ℂ) ^ (-s)‖ < 1 := hnorm_le_r0.trans_lt two_rpow_neg_half_lt_one
  have hinv_le : (1 - ‖((ω n : ℝ) : ℂ) ^ (-s)‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    inv_anti₀ (sub_pos.mpr two_rpow_neg_half_lt_one) (by linarith)
  have hsq_le : ‖((ω n : ℝ) : ℂ) ^ (-s)‖ ^ 2 ≤ (liNode (n + 1)) ^ (-(2 * σ₀)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hω_pos, neg_re, ← Real.rpow_natCast,
      ← Real.rpow_mul hω_pos.le, Nat.cast_ofNat, show -s.re * 2 = -(2 * s.re) by ring]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (liNode_pos (n + 1)) (hlow n) (by linarith))
  have hnode_rpow_nn : 0 ≤ (liNode (n + 1)) ^ (-(2 * σ₀)) :=
    Real.rpow_nonneg (liNode_pos (n + 1)).le _
  calc ‖-Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s)‖
      ≤ ‖((ω n : ℝ) : ℂ) ^ (-s)‖ ^ 2 * (1 - ‖((ω n : ℝ) : ℂ) ^ (-s)‖)⁻¹ / 2 :=
        norm_neg_log_one_sub_sub_self_le hnorm_lt1
    _ ≤ (liNode (n + 1)) ^ (-(2 * σ₀)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / 2 := by gcongr
    _ = ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / 2) * (liNode (n + 1)) ^ (-(2 * σ₀)) := by ring

private lemma differentiableOn_zetaLogRem₂ {ω : ℕ → ℝ} (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) :
    DifferentiableOn ℂ (zetaLogRem₂ ω) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs_re : 1 / 2 < s.re := hs
  let σ₀ : ℝ := (1 / 2 + s.re) / 2
  have hσ₀ : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp [σ₀]; linarith
  let U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hu_sum : Summable (fun n : ℕ ↦
      ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / 2) * (liNode (n + 1)) ^ (-(2 * σ₀))) :=
    (summable_liNode_succ_rpow_neg (by linarith : 1 < 2 * σ₀)).mul_left _
  have hterm_diff : ∀ n : ℕ,
      DifferentiableOn ℂ
        (fun w : ℂ ↦ -Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-w)) - ((ω n : ℝ) : ℂ) ^ (-w)) U := by
    intro n
    have hω_ge2 : 2 ≤ ω n :=
      (two_lt_liNode_one.le.trans (strictMono_liNode.monotone (Nat.le_add_left 1 n))).trans (hlow n)
    have hpow_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ((ω n : ℝ) : ℂ) ^ (-w)) U := fun w _ ↦
      (hasDerivAt_ofReal_cpow_neg_exp (by linarith) w).differentiableAt.differentiableWithinAt
    exact (((differentiableOn_const 1).sub hpow_diff).clog fun w hw ↦
      one_sub_mem_slitPlane_of_norm_lt_one
        ((norm_cpow_neg_le_two_rpow hω_ge2 (hσ₀.trans hw)).trans_lt
          two_rpow_neg_half_lt_one)).neg.sub hpow_diff
  have hdiffU : DifferentiableOn ℂ (zetaLogRem₂ ω) U :=
    differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hU_open
      fun n w hw ↦ norm_zetaLogRem₂_term_le hlow hσ₀ n (le_of_lt hw)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hσ₀_lt)).differentiableWithinAt

private lemma norm_zetaLogRem₂_le {ω : ℕ → ℝ} (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C₂ > (0 : ℝ), ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
      ‖zetaLogRem₂ ω ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C₂ := by
  let u : ℕ → ℝ := fun n ↦
    ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / 2) * (liNode (n + 1)) ^ (-(2 * σ₀))
  have hu_sum : Summable u :=
    (summable_liNode_succ_rpow_neg (by linarith : 1 < 2 * σ₀)).mul_left _
  have htsum_nn : 0 ≤ ∑' n : ℕ, u n := tsum_nonneg fun n ↦ by
    have : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := sub_pos.mpr two_rpow_neg_half_lt_one
    have : 0 ≤ (liNode (n + 1)) ^ (-(2 * σ₀)) := Real.rpow_nonneg (liNode_pos (n + 1)).le _
    positivity
  refine ⟨(∑' n : ℕ, u n) + 1, by linarith, fun σ hσ t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hle : ∀ n : ℕ,
      ‖-Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s)‖ ≤ u n :=
    fun n ↦ norm_zetaLogRem₂_term_le hlow hσ₀ n (by simpa [s] using hσ)
  have hsum_norm := hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖zetaLogRem₂ ω s‖
      ≤ ∑' n : ℕ, ‖-Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, u n := hsum_norm.tsum_le_tsum hle hu_sum
    _ ≤ (∑' n : ℕ, u n) + 1 := by linarith

private lemma cexp_tsum_add_zetaLogRem₂_eq_zeta {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp ((∑' n : ℕ, ((ω n : ℝ) : ℂ) ^ (-s)) + zetaLogRem₂ ω s) =
      zeta (Set.range ω) s := by
  have hsum1 : Summable (fun n : ℕ ↦ ((ω n : ℝ) : ℂ) ^ (-s)) :=
    ((summable_liNode_succ_rpow_neg hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hω.pos n), neg_re]
      exact Real.rpow_le_rpow_of_nonpos (liNode_pos (n + 1)) (hlow n) (by linarith)).of_norm
  have hsum2 : Summable
      (fun n : ℕ ↦ -Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) - ((ω n : ℝ) : ℂ) ^ (-s)) :=
    (((summable_liNode_succ_rpow_neg (by linarith : 1 < 2 * s.re)).mul_left _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_zetaLogRem₂_term_le hlow (by linarith) n le_rfl)).of_norm
  have hslit : ∀ n : ℕ, 1 - ((ω n : ℝ) : ℂ) ^ (-s) ∈ Complex.slitPlane := fun n ↦
    one_sub_mem_slitPlane_of_norm_lt_one ((norm_cpow_neg_le_two_rpow
      ((two_lt_liNode_one.le.trans (strictMono_liNode.monotone (Nat.le_add_left 1 n))).trans
        (hlow n)) (by linarith)).trans_lt two_rpow_neg_half_lt_one)
  have hlog_inv : ∀ n : ℕ, -Complex.log (1 - ((ω n : ℝ) : ℂ) ^ (-s)) =
      Complex.log ((1 - ((ω n : ℝ) : ℂ) ^ (-s))⁻¹) :=
    fun n ↦ (Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (hslit n))).symm
  have hsum_add : (∑' n : ℕ, ((ω n : ℝ) : ℂ) ^ (-s)) + zetaLogRem₂ ω s =
      ∑' n : ℕ, Complex.log ((1 - ((ω n : ℝ) : ℂ) ^ (-s))⁻¹) := by
    rw [zetaLogRem₂, ← hsum1.tsum_add hsum2]
    exact tsum_congr fun n ↦ by rw [← hlog_inv n]; ring
  have hsum_log : Summable (fun n : ℕ ↦ Complex.log ((1 - ((ω n : ℝ) : ℂ) ^ (-s))⁻¹)) :=
    (hsum1.add hsum2).congr fun n ↦ by rw [← hlog_inv n]; ring
  have hne : ∀ n : ℕ, (1 - ((ω n : ℝ) : ℂ) ^ (-s))⁻¹ ≠ 0 :=
    fun n ↦ inv_ne_zero (Complex.slitPlane_ne_zero (hslit n))
  have habsc : zetaAbscissa (Set.range ω) < (s.re : EReal) :=
    (zetaAbscissa_range_le_one_of_liNode_le hω hlow).trans_lt
      (by simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.mpr hs)
  rw [hsum_add, Complex.cexp_tsum_eq_tprod hne hsum_log, ← zeta_range_eq_tprod hω habsc]

/-- Analytic continuation and zero-free exponential representation of the Beurling zeta function:
given a Beurling prime sequence $\omega$ with $\omega(n) \in (\mathrm{liNode}(n + 1),
\mathrm{liNode}(n + 2))$ satisfying the exponential-sum error bound on
$\sum_{\omega_n \le x} \omega_n^{-i t} - \int_{x_1}^x u^{-i t}\,\mathrm{modLiIntegrand}(u)\,du$,
there exists a holomorphic function $Z$ on $\{\mathrm{Re}(s) > 1/2\}$ such that
$\zeta_{\mathrm{range}(\omega)}(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ and
$\lVert Z(\sigma + i t) \rVert \le C(\sigma_0)\sqrt{\log(|t| + 2)}$ uniformly for
$\sigma \ge \sigma_0 > 1/2$ and $t \in \mathbb{R}$. -/
theorem exists_zeta_expZ_of_expSum_bound {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    (hExp : ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      ‖(∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
        ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ)‖ ≤
        C * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1)))) :
    ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → zeta (Set.range ω) s = s * Complex.exp (Z s) / (s - 1)) ∧
      (∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
        ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
          ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) := by
  have hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n := fun n ↦ (hIoo n).1.le
  obtain ⟨C, hC_pos, hExp⟩ := hExp
  refine ⟨fun s ↦ zetaLogRem₁ ω s + zetaLogRem₂ ω s, ?_, ?_, ?_⟩
  · exact ((differentiableOn_zetaLogRem₁ hIoo).mono fun s hs ↦ by
        change 0 < s.re; change 1 / 2 < s.re at hs; linarith).add
      (differentiableOn_zetaLogRem₂ hlow)
  · intro s hs
    have hZ1 := zetaLogRem₁_eq_sub_of_one_lt_re hIoo hs
    have hL := cexp_integral_modLiIntegrand_eq hs
    have hZ2 := cexp_tsum_add_zetaLogRem₂_eq_zeta hω hlow hs
    let L : ℂ := ∫ u in Set.Ioi (1 : ℝ), ((u : ℝ) : ℂ) ^ (-s) * (modLiIntegrand u : ℂ)
    calc zeta (Set.range ω) s
        = Complex.exp ((∑' n : ℕ, ((ω n : ℝ) : ℂ) ^ (-s)) + zetaLogRem₂ ω s) := hZ2.symm
      _ = Complex.exp (L + (zetaLogRem₁ ω s + zetaLogRem₂ ω s)) := by congr 1; rw [hZ1]; ring
      _ = Complex.exp L * Complex.exp (zetaLogRem₁ ω s + zetaLogRem₂ ω s) := Complex.exp_add _ _
      _ = s * Complex.exp (zetaLogRem₁ ω s + zetaLogRem₂ ω s) / (s - 1) := by rw [hL]; ring
  · intro σ₀ hσ₀
    obtain ⟨C₁, hC₁, hbd1⟩ := zetaLogRem₁_bound_of_expSum hIoo hC_pos hExp hσ₀
    obtain ⟨C₂, hC₂, hbd2⟩ := norm_zetaLogRem₂_le hlow hσ₀
    have hsq2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
    refine ⟨C₁ + C₂ / Real.sqrt (Real.log 2), by positivity, fun σ hσ t ↦ ?_⟩
    have hC2_le : C₂ ≤ C₂ * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) :=
      le_mul_of_one_le_right hC₂.le (one_le_sqrt_log_add_two_div t)
    calc ‖zetaLogRem₁ ω ((σ : ℂ) + (t : ℂ) * I) + zetaLogRem₂ ω ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ ‖zetaLogRem₁ ω ((σ : ℂ) + (t : ℂ) * I)‖ +
            ‖zetaLogRem₂ ω ((σ : ℂ) + (t : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ C₁ * Real.sqrt (Real.log (|t| + 2)) + C₂ := add_le_add (hbd1 σ hσ t) (hbd2 σ hσ t)
      _ ≤ C₁ * Real.sqrt (Real.log (|t| + 2)) +
            C₂ * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) :=
          add_le_add le_rfl hC2_le
      _ = (C₁ + C₂ / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2)) := by ring

/-! ### 4. Finite-Prime Deletion Stability and Analytic Extension Consequences -/

/-- Stability of the convergence abscissa and holomorphic representation
$\zeta_P(s) = s e^{Z(s)} / (s - 1)$ under finite prime deletion: removing $\omega(S)$ for any
`S : Finset ℕ` preserves $\sigma_c(\zeta_P) \le 1$, holomorphy on $\{\mathrm{Re}(s) > 1/2\}$,
and the uniform vertical growth bound $\lVert Z'(\sigma + i t) \rVert \le
C(\sigma_0)\sqrt{\log(|t| + 2)}$. -/
theorem exists_zeta_sdiff_expZ_of_expZ {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) (S : Finset ℕ) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta (Set.range ω) s = s * Complex.exp (Z s) / (s - 1))
    (hZ_bound : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
        ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) :
    zetaAbscissa (Set.range ω \ ω '' (S : Set ℕ)) ≤ 1 ∧
      ∃ Z' : ℂ → ℂ,
        DifferentiableOn ℂ Z' {s : ℂ | 1 / 2 < s.re} ∧
        (∀ s : ℂ, 1 < s.re →
          zeta (Set.range ω \ ω '' (S : Set ℕ)) s = s * Complex.exp (Z' s) / (s - 1)) ∧
        (∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
          ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
            ‖Z' ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) := by
  classical
  have hω_ge2 : ∀ k : ℕ, 2 ≤ ω k := fun k ↦
    (two_lt_liNode_one.le.trans (strictMono_liNode.monotone (Nat.le_add_left 1 k))).trans (hlow k)
  have hslit : ∀ k : ℕ, ∀ s : ℂ, 1 / 2 < s.re →
      1 - ((ω k : ℝ) : ℂ) ^ (-s) ∈ Complex.slitPlane := fun k s hs ↦
    one_sub_mem_slitPlane_of_norm_lt_one
      ((norm_cpow_neg_le_two_rpow (hω_ge2 k) hs).trans_lt two_rpow_neg_half_lt_one)
  have habsc_le := zetaAbscissa_range_le_one_of_liNode_le hω hlow
  refine ⟨(zetaAbscissa_mono Set.sdiff_subset).trans habsc_le,
    fun s ↦ Z s + ∑ k ∈ S, Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s)), ?_, ?_, ?_⟩
  · refine hZ_diff.add (DifferentiableOn.fun_sum fun k _ ↦ ?_)
    have hpow : DifferentiableOn ℂ (fun s : ℂ ↦ ((ω k : ℝ) : ℂ) ^ (-s)) {s : ℂ | 1 / 2 < s.re} :=
      fun s _ ↦
        (hasDerivAt_ofReal_cpow_neg_exp (hω.pos k) s).differentiableAt.differentiableWithinAt
    exact ((differentiableOn_const 1).sub hpow).clog fun s hs ↦ hslit k s hs
  · intro s hs
    have hs_absc : zetaAbscissa (Set.range ω) < (s.re : EReal) :=
      habsc_le.trans_lt (by simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.mpr hs)
    have hT_sub : ((S.image ω : Finset ℝ) : Set ℝ) ⊆ Set.range ω := by
      rw [Finset.coe_image]; exact Set.image_subset_range ω (S : Set ℕ)
    have hdel := zeta_sdiff_finset hω.isPrimeSet_range hT_sub hs_absc
    rw [Finset.coe_image] at hdel
    rw [hdel, Finset.prod_image (fun a _ b _ h ↦ hω.strictMono.injective h), hZ_eq s hs,
      Complex.exp_add, Complex.exp_sum]
    have hprod_eq : ∏ k ∈ S, Complex.exp (Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))) =
        ∏ k ∈ S, (1 - ((ω k : ℝ) : ℂ) ^ (-s)) :=
      Finset.prod_congr rfl fun k _ ↦
        Complex.exp_log (Complex.slitPlane_ne_zero (hslit k s (by linarith)))
    rw [hprod_eq]; ring
  · intro σ₀ hσ₀
    obtain ⟨C, hC_pos, hCZ⟩ := hZ_bound σ₀ hσ₀
    let r₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos two_pos _
    have hr₀_lt1 : r₀ < 1 := two_rpow_neg_half_lt_one
    let M₀ : ℝ := r₀ ^ 2 * (1 - r₀)⁻¹ / 2 + r₀
    have hM₀_nn : 0 ≤ M₀ := by have : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt1; positivity
    have hsq2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
    refine ⟨C + (S.card : ℝ) * M₀ / Real.sqrt (Real.log 2), by positivity, fun σ hσ t ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : 1 / 2 < s.re := by
      have hre : s.re = σ := by simp [s]
      linarith
    have hsum_le : ‖∑ k ∈ S, Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))‖ ≤ (S.card : ℝ) * M₀ := by
      calc ‖∑ k ∈ S, Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ k ∈ S, ‖Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ S, M₀ := Finset.sum_le_sum fun k _ ↦ by
            have hnorm_le : ‖((ω k : ℝ) : ℂ) ^ (-s)‖ ≤ r₀ :=
              norm_cpow_neg_le_two_rpow (hω_ge2 k) hs_re
            have hnorm_lt : ‖-((ω k : ℝ) : ℂ) ^ (-s)‖ < 1 := by
              rw [norm_neg]; exact hnorm_le.trans_lt hr₀_lt1
            have hlog_le := Complex.norm_log_one_add_le hnorm_lt
            rw [← sub_eq_add_neg, norm_neg] at hlog_le
            have hinv_le : (1 - ‖((ω k : ℝ) : ℂ) ^ (-s)‖)⁻¹ ≤ (1 - r₀)⁻¹ :=
              inv_anti₀ (sub_pos.mpr hr₀_lt1) (by linarith)
            have hinv_nn : 0 ≤ (1 - ‖((ω k : ℝ) : ℂ) ^ (-s)‖)⁻¹ :=
              inv_nonneg.mpr (by linarith [hnorm_le.trans_lt hr₀_lt1])
            refine hlog_le.trans ?_; dsimp [M₀]; gcongr
        _ = (S.card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ℝ) * M₀ ≤
        ((S.card : ℝ) * M₀) * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) :=
      le_mul_of_one_le_right (by positivity) (one_le_sqrt_log_add_two_div t)
    calc ‖Z s + ∑ k ∈ S, Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))‖
        ≤ ‖Z s‖ + ‖∑ k ∈ S, Complex.log (1 - ((ω k : ℝ) : ℂ) ^ (-s))‖ := norm_add_le _ _
      _ ≤ C * Real.sqrt (Real.log (|t| + 2)) + (S.card : ℝ) * M₀ :=
          add_le_add (hCZ σ hσ t) hsum_le
      _ ≤ C * Real.sqrt (Real.log (|t| + 2)) +
            ((S.card : ℝ) * M₀) * (Real.sqrt (Real.log (|t| + 2)) / Real.sqrt (Real.log 2)) :=
          add_le_add le_rfl hcard_le
      _ = (C + (S.card : ℝ) * M₀ / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log (|t| + 2)) := by
          ring

/-- Analytic continuation, nonvanishing, and simple-pole consequences of the exponential
representation $\zeta_P(s) = s e^{Z(s)} / (s - 1)$: the meromorphic function
$F(s) = s e^{Z(s)} / (s - 1)$ is holomorphic and nonvanishing on
$\{\mathrm{Re}(s) > 1/2\} \setminus \{1\}$, agrees with $\zeta_P(s)$ on $\{\mathrm{Re}(s) > 1\}$,
and has a simple pole at $s = 1$ with nonzero residue $e^{Z(1)}$. -/
theorem analyticExtension_properties_of_expZ {P : Set ℝ} {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ s * Complex.exp (Z s) / (s - 1))
      ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
    (∀ s : ℂ, 1 < s.re → s * Complex.exp (Z s) / (s - 1) = zeta P s) ∧
    (∀ s ∈ {s : ℂ | 1 / 2 < s.re} \ {1}, s * Complex.exp (Z s) / (s - 1) ≠ 0) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * (s * Complex.exp (Z s) / (s - 1)))
      (𝓝[≠] 1) (𝓝 (Complex.exp (Z 1))) ∧
    Complex.exp (Z 1) ≠ 0 := by
  refine ⟨?_, fun s hs ↦ (hZ_eq s hs).symm, ?_, ?_, Complex.exp_ne_zero (Z 1)⟩
  · exact (differentiableOn_id.mul (hZ_diff.mono Set.sdiff_subset).cexp).div
      (differentiableOn_id.sub (differentiableOn_const 1)) fun s hs ↦ sub_ne_zero.mpr hs.2
  · rintro s ⟨hs_re, hs_ne⟩
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by change 1 / 2 < s.re at hs_re; linarith)
    exact div_ne_zero (mul_ne_zero hs0 (Complex.exp_ne_zero (Z s))) (sub_ne_zero.mpr hs_ne)
  · have hU_open : IsOpen {s : ℂ | 1 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hZ_cont : ContinuousAt Z 1 :=
      (hZ_diff.differentiableAt
        (hU_open.mem_nhds (by change 1 / 2 < (1 : ℂ).re; norm_num))).continuousAt
    have hnum_cont : ContinuousAt (fun s : ℂ ↦ s * Complex.exp (Z s)) 1 :=
      continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp hZ_cont)
    have htend : Tendsto (fun s : ℂ ↦ s * Complex.exp (Z s)) (𝓝[≠] 1) (𝓝 (Complex.exp (Z 1))) := by
      simpa only [one_mul] using hnum_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hs1]

end Papers.arxiv_2301_11782
