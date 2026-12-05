module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.BenesBuild
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Fine-Grained `rETH` Lower Bounds for `⊕cp-Hom` on Beneš-Routing Graph Families

This module establishes the fine-grained `rETH` lower bound `f(|Q|) · |G|^{o(|V(Q)| / log |V(Q)|)}`
for `⊕cp-Hom` on any family of graphs `{Q_d}_{d ≥ 2}` with no isolated vertices,
`2^d ≤ |V(Q_d)| ≤ C_V · d · 2^d`, and embedded `BenesRouter (Q_d) d` instances, and instantiates it
for both:
- `subdivGraph (wBenes d)` (1-subdivided wrapped Beneš networks, for `P_2`-packings in §3.2), and
- `lineGraph (cbBenes d)` (line graphs of cubic Beneš networks, for triangle packings in §3.1).
-/

public section

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2301_01696

private theorem two_pow_div_add_three_le {D N : ℕ} (hN : 0 < N) (m : ℕ) :
    ((2 ^ (D * (12 * m / N + 3)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (3 * D) * (2 : ℝ) ^ (((12 * (D : ℝ)) / (N : ℝ)) * (m : ℝ)) := by
  have hdiv : ((12 * m / N : ℕ) : ℝ) ≤ (12 : ℝ) * (m : ℝ) / (N : ℝ) := by
    have h1 : (12 * m / N) * N ≤ 12 * m := Nat.div_mul_le_self (12 * m) N
    have h2 : ((12 * m / N : ℕ) : ℝ) * (N : ℝ) ≤ (12 : ℝ) * (m : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr h2
  have hexp : ((D * (12 * m / N + 3) : ℕ) : ℝ) ≤
      ((3 * D : ℕ) : ℝ) + ((12 * (D : ℝ)) / (N : ℝ)) * (m : ℝ) := by
    push_cast
    have hmul : (D : ℝ) * ((12 * m / N : ℕ) : ℝ) ≤ (D : ℝ) * ((12 : ℝ) * (m : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg D)
    linarith [show (D : ℝ) * ((12 : ℝ) * (m : ℝ) / (N : ℝ)) =
      ((12 * (D : ℝ)) / (N : ℝ)) * (m : ℝ) by ring]
  calc ((2 ^ (D * (12 * m / N + 3)) : ℕ) : ℝ)
      = (2 : ℝ) ^ ((D * (12 * m / N + 3) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ (((3 * D : ℕ) : ℝ) + ((12 * (D : ℝ)) / (N : ℝ)) * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ (3 * D) * (2 : ℝ) ^ (((12 * (D : ℝ)) / (N : ℝ)) * (m : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]

private theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * a ^ k + (2 : ℝ) ^ k * b ^ k := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [mul_pow] at h2
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at h2
    have : 0 ≤ (2 : ℝ) ^ k * a ^ k := by positivity
    linarith
  · rw [max_eq_left hba] at h2
    have : 0 ≤ (2 : ℝ) ^ k * b ^ k := by positivity
    linarith

private theorem exists_computableInO_benesSeed :
    ∃ C D : ℕ,
      ComputableInO
        (fun p : (ℕ × ℕ) × ℕ => p.1.1 * (2 ^ (12 * p.2 / p.1.2 + 3) + 1))
        (encPair (encPair encUnary encUnary) encUnary) encUnary
        (fun p => C * 2 ^ (D * (12 * p.2 / p.1.2 + 3)) *
          ((encPair (encPair encUnary encUnary) encUnary p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * (12 * p.2 / p.1.2 + 3)) *
          ((encPair (encPair encUnary encUnary) encUnary p).length + 1) ^ D) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 * (q.2 + 1))
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
          (ComputableInPolyTime.fst encIn encUnary)))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encIn encUnary)
        (ComputableInPolyTime.const 1))
  have hexp : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => 12 * p.2 / p.1.2 + 3) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_div'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 12)
          (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary))
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)))
      (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.exists_computableInO_pad hbase hexp

private theorem log_ratio_le_of_benes {d C_V v : ℕ} (hd : 2 ≤ d) (hCV : 1 ≤ C_V)
    (hv_lo : 2 ^ d ≤ v) (hv_hi : v ≤ C_V * d * 2 ^ d) :
    (v : ℝ) / max 1 (Real.log (v : ℝ)) ≤ ((C_V : ℝ) / Real.log 2) * (2 ^ d : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hv_ge : (2 ^ d : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_lo
  have hlog_ge : (d : ℝ) * Real.log 2 ≤ Real.log (v : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ d) ≤ Real.log (v : ℝ) :=
      Real.log_le_log h2d_pos hv_ge
    rwa [Real.log_pow] at h1
  have hden_ge : (d : ℝ) * Real.log 2 ≤ max 1 (Real.log (v : ℝ)) :=
    hlog_ge.trans (le_max_right 1 _)
  have hden_pos : 0 < (d : ℝ) * Real.log 2 := mul_pos hd_pos hlog2_pos
  have hnum_le : (v : ℝ) ≤ (C_V : ℝ) * (d : ℝ) * (2 ^ d : ℝ) := by exact_mod_cast hv_hi
  calc (v : ℝ) / max 1 (Real.log (v : ℝ))
      ≤ ((C_V : ℝ) * (d : ℝ) * (2 ^ d : ℝ)) / ((d : ℝ) * Real.log 2) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = ((C_V : ℝ) / Real.log 2) * (2 ^ d : ℝ) := by
        field_simp [hd_pos.ne', hlog2_pos.ne']

private theorem benes_Tℓ_le_aux {VQ N C_ℓ0 D_ℓ0 : ℕ} {δ : ℝ}
    (hN_pos : 0 < N) (hδ : 0 < δ) (hrate_Dℓ : (12 * (D_ℓ0 : ℝ)) / (N : ℝ) ≤ δ) (m : ℕ) :
    let L_pair_u : ℕ := 2 * (2 * VQ + 1 + N) + 2
    ((((encUnary m).length + (encUnary m).length) +
      C_ℓ0 * 2 ^ (D_ℓ0 * (12 * m / N + 3)) *
        ((encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1) ^ D_ℓ0 : ℕ) : ℝ) ≤
    ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0 : ℕ) : ℝ) *
      (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) +
      ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0 : ℕ) : ℝ) := by
  intro L_pair_u
  have hpair_m : (encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1 ≤
      L_pair_u * (m + 1) := by
    have hlen1 := length_encPair ((VQ, N), m)
      (enc₁ := encPair encUnary encUnary) (enc₂ := encUnary)
    have hlen2 := length_encPair (VQ, N) (enc₁ := encUnary) (enc₂ := encUnary)
    have hu1 : (encUnary VQ).length = VQ := by simp
    have hu2 : (encUnary N).length = N := by simp
    have hu3 : (encUnary m).length = m := by simp
    rw [hlen1, hlen2, hu1, hu2, hu3]; dsimp only [L_pair_u]; nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpow_m :
      (((encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1 : ℕ) : ℝ) ^ D_ℓ0 ≤
      (L_pair_u : ℝ) ^ D_ℓ0 * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
    have h1 : (((encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1 : ℕ) : ℝ) ^
        D_ℓ0 ≤ ((L_pair_u : ℝ) * ((m : ℝ) + 1)) ^ D_ℓ0 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair_m) D_ℓ0
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (le_max_right 1 D_ℓ0)) (by positivity))
  have h2m : ((2 ^ (D_ℓ0 * (12 * m / N + 3)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (3 * D_ℓ0) * (2 : ℝ) ^ (δ * (m : ℝ)) :=
    (two_pow_div_add_three_le (D := D_ℓ0) hN_pos m).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hrate_Dℓ (Nat.cast_nonneg m))) (by positivity))
  have hm1 : ((encUnary m).length + (encUnary m).length : ℝ) ≤
      2 * ((2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0)) := by
    have hlen : (encUnary m).length = m := by simp
    rw [hlen]
    have hY : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hP : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
      simpa using pow_le_pow_right₀ (by linarith) (le_max_left 1 D_ℓ0)
    nlinarith
  have hterm2 : (C_ℓ0 : ℝ) * ((2 ^ (D_ℓ0 * (12 * m / N + 3)) : ℕ) : ℝ) *
      (((encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1 : ℕ) : ℝ) ^ D_ℓ0 ≤
      ((C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (L_pair_u : ℝ) ^ D_ℓ0) *
        (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
    calc _ ≤ (C_ℓ0 : ℝ) * ((2 : ℝ) ^ (3 * D_ℓ0) * (2 : ℝ) ^ (δ * (m : ℝ))) *
          ((L_pair_u : ℝ) ^ D_ℓ0 * ((m : ℝ) + 1) ^ (max 1 D_ℓ0)) := by gcongr
      _ = _ := by ring
  have hnn : (0 : ℝ) ≤ 2 + (C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (L_pair_u : ℝ) ^ D_ℓ0 := by
    positivity
  push_cast at h2m hpow_m hterm2 ⊢
  have hdist : (2 + (C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (L_pair_u : ℝ) ^ D_ℓ0) *
      (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) =
      2 * ((2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0)) +
      ((C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (L_pair_u : ℝ) ^ D_ℓ0) *
        (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by ring
  linarith only [hm1, hterm2, hnn, hdist]

private theorem benes_gs_pow_aux {d : ℕ} {Qd : Graph} (Rd : BenesRouter Qd d)
    {δ ε μR : ℝ} (hε_pos : 0 < ε) (hμR_nonneg : 0 ≤ μR)
    (hεμ_le : ε * μR ≤ δ * ((2 ^ d : ℕ) : ℝ) / 24) (φ : CNF ℕ) (w : List Bool) :
    let VQ := Qd.distinctVertices.length
    let plan := buildPlan Qd d Rd φ
    let matInst := materializePlan plan (2 ^ plan.rounds)
    let B_gs : ℝ := (600 * (VQ + 1) ^ 2 : ℕ)
    ((graphSize (filterCpHomByBits matInst w).host + 2 : ℕ) : ℝ) ^ (ε * μR) ≤
      B_gs ^ (ε * μR) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
  intro VQ plan matInst B_gs
  set N : ℕ := 2 ^ d
  have hN_pos : 0 < N := Nat.two_pow_pos d
  have hfilt_gs := graphSize_filterCpHomByBits_le matInst w
  have hmat_gs := graphSize_materializePlan_le plan (2 ^ plan.rounds)
  have hplan_pat : plan.pattern = Qd := buildPlan_pattern Qd d Rd φ
  have hpat : matInst.pattern = Qd := hplan_pat
  have hN1 : VQ * (2 ^ plan.rounds + 1) ≤ 2 * VQ * 2 ^ plan.rounds := by
    have hpos : 1 ≤ 2 ^ plan.rounds := Nat.one_le_two_pow; nlinarith
  have hgs1 : graphSize (filterCpHomByBits matInst w).host + 2 ≤
      600 * (VQ + 1) ^ 2 * 2 ^ (2 * (12 * φ.length / N)) := by
    have hr : plan.rounds ≤ 12 * φ.length / N + 3 := buildPlan_rounds_le Qd d Rd φ
    have hpow_r : 2 ^ plan.rounds ≤ 8 * 2 ^ (12 * φ.length / N) := by
      calc 2 ^ plan.rounds ≤ 2 ^ (12 * φ.length / N + 3) := Nat.pow_le_pow_right (by decide) hr
        _ = 8 * 2 ^ (12 * φ.length / N) := by rw [pow_add]; ring
    have hsq : (2 * VQ * 2 ^ plan.rounds) ^ 2 ≤
        256 * VQ ^ 2 * 2 ^ (2 * (12 * φ.length / N)) := by
      have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2 * VQ) hpow_r) 2
      calc (2 * VQ * 2 ^ plan.rounds) ^ 2
          ≤ (2 * VQ * (8 * 2 ^ (12 * φ.length / N))) ^ 2 := h1
        _ = 256 * VQ ^ 2 * (2 ^ (12 * φ.length / N)) ^ 2 := by ring
        _ = 256 * VQ ^ 2 * 2 ^ (2 * (12 * φ.length / N)) := by rw [← pow_mul, mul_comm 2]
    have hsq' : (VQ * (2 ^ plan.rounds + 1)) ^ 2 ≤ (2 * VQ * 2 ^ plan.rounds) ^ 2 :=
      Nat.pow_le_pow_left hN1 2
    have hlin : VQ * (2 ^ plan.rounds + 1) ≤ (VQ * (2 ^ plan.rounds + 1)) ^ 2 :=
      Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hpow_pos : 1 ≤ 2 ^ (2 * (12 * φ.length / N)) := Nat.one_le_two_pow
    have hfilt' : graphSize (filterCpHomByBits matInst w).host ≤ graphSize matInst.host + VQ := by
      simpa [hpat, VQ] using hfilt_gs
    have hmat' : graphSize matInst.host ≤
        VQ * (2 ^ plan.rounds + 1) + (VQ * (2 ^ plan.rounds + 1)) ^ 2 := by
      simpa [matInst, plan, hplan_pat, VQ] using hmat_gs
    have hVQ_le : VQ + 2 ≤ 3 * (VQ + 1) ^ 2 := by nlinarith
    have hVQ2_le : VQ ^ 2 ≤ (VQ + 1) ^ 2 := by nlinarith
    nlinarith
  have hgsR : ((graphSize (filterCpHomByBits matInst w).host + 2 : ℕ) : ℝ) ≤
      B_gs * ((2 : ℝ) ^ (2 * (12 * φ.length / N))) := by
    have hcast : ((graphSize (filterCpHomByBits matInst w).host + 2 : ℕ) : ℝ) ≤
        ((600 * (VQ + 1) ^ 2 * 2 ^ (2 * (12 * φ.length / N)) : ℕ) : ℝ) := by exact_mod_cast hgs1
    simpa [B_gs] using hcast
  have hpow : ((graphSize (filterCpHomByBits matInst w).host + 2 : ℕ) : ℝ) ^ (ε * μR) ≤
      B_gs ^ (ε * μR) * (2 : ℝ) ^ (((2 * (12 * φ.length / N) : ℕ) : ℝ) * (ε * μR)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hgsR (mul_nonneg hε_pos.le hμR_nonneg)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at h1
    exact h1
  have hdivR : ((12 * φ.length / N : ℕ) : ℝ) ≤ (12 : ℝ) * (φ.length : ℝ) / (N : ℝ) := by
    have h1 : (12 * φ.length / N) * N ≤ 12 * φ.length := Nat.div_mul_le_self _ _
    have h2 : ((12 * φ.length / N : ℕ) : ℝ) * (N : ℝ) ≤ (12 : ℝ) * (φ.length : ℝ) := by
      exact_mod_cast h1
    exact (le_div_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < N)).mpr h2
  have hexp : ((2 * (12 * φ.length / N) : ℕ) : ℝ) * (ε * μR) ≤ δ * (φ.length : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have h2div : ((2 * (12 * φ.length / N) : ℕ) : ℝ) ≤ 24 * (φ.length : ℝ) / (N : ℝ) := by
      push_cast
      have h2d := mul_le_mul_of_nonneg_left hdivR (by norm_num : (0 : ℝ) ≤ 2)
      have hring : 2 * ((12 : ℝ) * (φ.length : ℝ) / (N : ℝ)) =
          24 * (φ.length : ℝ) / (N : ℝ) := by ring
      linarith only [h2d, hring]
    calc ((2 * (12 * φ.length / N) : ℕ) : ℝ) * (ε * μR)
        ≤ (24 * (φ.length : ℝ) / (N : ℝ)) * (δ * (N : ℝ) / 24) :=
          mul_le_mul h2div hεμ_le (mul_nonneg hε_pos.le hμR_nonneg) (by positivity)
      _ = δ * (φ.length : ℝ) := by field_simp [hN_ne]
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))

private theorem benes_verifier_time_aux
    {d C_mat D_mat d_bp d_filt d_enc c_dec : ℕ} {Qd : Graph} (Rd : BenesRouter Qd d)
    {f : ℕ → ℕ} {t_val : ℕ}
    {δ ε μR K_mat K_filt K_encW K_encP K_gs : ℝ} (hδ0 : 0 ≤ δ)
    (hK_mat0 : 0 ≤ K_mat) (hK_filt0 : 0 ≤ K_filt)
    (hK_encW0 : 0 ≤ K_encW) (hK_encP0 : 0 ≤ K_encP) (hK_gs0 : 0 ≤ K_gs)
    (hrate_Dmat : (12 * (D_mat : ℝ)) / ((2 ^ d : ℕ) : ℝ) ≤ δ)
    (hrate_filt : (12 * ((D_mat * d_filt : ℕ) : ℝ)) / ((2 ^ d : ℕ) : ℝ) ≤ δ)
    (hrate_enc : (12 * ((D_mat * d_filt * d_enc : ℕ) : ℝ)) / ((2 ^ d : ℕ) : ℝ) ≤ δ)
    (φ : CNF ℕ) (w : List Bool)
    (hTmat_le : ((C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
        ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat : ℕ) : ℝ) ≤
      K_mat * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / ((2 ^ d : ℕ) : ℝ)) * (φ.length : ℝ)) *
        (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat)))
    (hfilt_pow : (((encPair encCpHomInstance encBits
        (materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds), w)).length :
        ℝ) + 1) ^ d_filt ≤
      (2 : ℝ) ^ d_filt * ((w.length : ℝ) + 1) ^ d_filt +
      K_filt * ((2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) * (φ.length : ℝ)) *
        (((encCNF φ).length : ℝ) + 1) ^ (max d_bp (d_bp * D_mat) * d_filt)))
    (hfilt_enc_pow : (((encCpHomInstance (filterCpHomByBits
        (materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds)) w)).length :
        ℝ) + 1) ^ d_enc ≤
      K_encW * ((w.length : ℝ) + 1) ^ (d_filt * d_enc) +
      K_encP * ((2 : ℝ) ^ ((12 * ((D_mat * d_filt * d_enc : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) *
        (φ.length : ℝ)) *
        (((encCNF φ).length : ℝ) + 1) ^ (max d_bp (d_bp * D_mat) * d_filt * d_enc)))
    (hgs_pow : ((graphSize (filterCpHomByBits
        (materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds)) w).host +
        2 : ℕ) : ℝ) ^ (ε * μR) ≤ K_gs * (2 : ℝ) ^ (δ * (φ.length : ℝ)))
    (ht_dec : (t_val : ℝ) ≤
      (c_dec : ℝ) * (((encCpHomInstance (filterCpHomByBits
        (materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds)) w)).length :
        ℝ) + 1) ^ d_enc +
      (c_dec : ℝ) * (f (graphSize Qd) : ℝ) * ((graphSize (filterCpHomByBits
        (materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds)) w).host +
        2 : ℕ) : ℝ) ^ (ε * μR) + (c_dec : ℝ)) :
    let d_w : ℕ := max 1 (max d_filt (d_filt * d_enc))
    let d_m : ℕ := max d_bp (d_bp * D_mat)
    let e_v : ℕ := max 1 (max d_bp (max (d_bp * D_mat) (max (d_m * d_filt) (d_m * d_filt * d_enc))))
    let B_W : ℝ := 2 + (2 : ℝ) ^ d_filt + (c_dec : ℝ) * K_encW
    let B_P : ℝ := 5 + K_mat + K_filt +
      (c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f (graphSize Qd) : ℝ) * K_gs
    let C_v : ℕ := ⌈max B_W B_P⌉₊ + c_dec + 1
    let matInst := materializePlan (buildPlan Qd d Rd φ) (2 ^ (buildPlan Qd d Rd φ).rounds)
    (((((encPair encCNF encBits (φ, w)).length +
      (((encCNF φ).length + 1) ^ d_bp +
        C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
          ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat) +
      (encPair encCNF encBits (φ, w)).length) +
      ((encPair encCpHomInstance encBits (matInst, w)).length + 1) ^ d_filt) + t_val : ℕ) : ℝ) ≤
    (C_v : ℝ) * (((w.length : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ * (φ.length : ℝ)) * (((encCNF φ).length : ℝ) + 1) ^ e_v) + (C_v : ℝ) := by
  intro d_w d_m e_v B_W B_P C_v matInst
  let L : ℝ := ((encCNF φ).length : ℝ) + 1
  let W : ℝ := (w.length : ℝ) + 1
  let X : ℝ := (2 : ℝ) ^ (δ * (φ.length : ℝ)) * L ^ e_v
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (encCNF φ).length]
  have hW1 : (1 : ℝ) ≤ W := by dsimp only [W]; linarith [Nat.cast_nonneg (α := ℝ) w.length]
  have hW_pow : ∀ k, k ≤ d_w → W ^ k ≤ W ^ d_w := fun k hk => pow_le_pow_right₀ hW1 hk
  have hX_pow : ∀ a b : ℕ, (12 * (a : ℝ)) / ((2 ^ d : ℕ) : ℝ) ≤ δ → b ≤ e_v →
      (2 : ℝ) ^ ((12 * (a : ℝ) / ((2 ^ d : ℕ) : ℝ)) * (φ.length : ℝ)) * L ^ b ≤ X :=
    fun a b ha hb =>
    mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))
      (pow_le_pow_right₀ hL1 hb) (by positivity) (by positivity)
  have hPW : ((encPair encCNF encBits (φ, w)).length : ℝ) ≤ 2 * L + W := by
    have h := length_encPair (φ, w) (enc₁ := encCNF) (enc₂ := encBits)
    simp only [encBits, Function.Embedding.refl_apply] at h ⊢
    rw [h]; dsimp only [L, W]; push_cast; linarith
  have hL_X : L ≤ X := by
    have h1 : L ≤ L ^ e_v := by simpa using pow_le_pow_right₀ hL1 (le_max_left 1 _)
    exact h1.trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by norm_num) (by positivity)))
  have hbp_X : L ^ d_bp ≤ X :=
    (pow_le_pow_right₀ hL1 (by omega)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
  have hTmat_X : ((C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
      ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat : ℕ) : ℝ) ≤ K_mat * X :=
    hTmat_le.trans (mul_le_mul_of_nonneg_left (hX_pow D_mat (d_bp * D_mat) hrate_Dmat (by omega))
      hK_mat0)
  have hfilt_X : (((encPair encCpHomInstance encBits (matInst, w)).length : ℝ) + 1) ^ d_filt ≤
      (2 : ℝ) ^ d_filt * W ^ d_w + K_filt * X := by
    have hW' : W ^ d_filt ≤ W ^ d_w := hW_pow d_filt (by omega)
    have hX' := hX_pow (D_mat * d_filt) (d_m * d_filt) hrate_filt (by omega)
    have h2 := mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d_filt)
    have h3 := mul_le_mul_of_nonneg_left hX' hK_filt0
    dsimp only [W, L, matInst] at h2 h3 ⊢; linarith only [hfilt_pow, h2, h3]
  have htdec_X : (t_val : ℝ) ≤
      (c_dec : ℝ) * K_encW * W ^ d_w +
      ((c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f (graphSize Qd) : ℝ) * K_gs) * X + (c_dec : ℝ) := by
    have hW' : W ^ (d_filt * d_enc) ≤ W ^ d_w := hW_pow (d_filt * d_enc) (by omega)
    have hX1' := hX_pow (D_mat * d_filt * d_enc) (d_m * d_filt * d_enc) hrate_enc (by omega)
    have hX2' : (2 : ℝ) ^ (δ * (φ.length : ℝ)) ≤ X :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
    have h2' : (((encCpHomInstance (filterCpHomByBits matInst w)).length : ℝ) + 1) ^ d_enc ≤
        K_encW * W ^ d_w + K_encP * X := by
      have ha := mul_le_mul_of_nonneg_left hW' hK_encW0
      have hb := mul_le_mul_of_nonneg_left hX1' hK_encP0
      dsimp only [W, L, matInst] at ha hb ⊢; linarith only [hfilt_enc_pow, ha, hb]
    have h3' : (f (graphSize Qd) : ℝ) *
        ((graphSize (filterCpHomByBits matInst w).host + 2 : ℕ) : ℝ) ^ (ε * μR) ≤
        (f (graphSize Qd) : ℝ) * K_gs * X := by
      have ha := mul_le_mul_of_nonneg_left (hgs_pow.trans (mul_le_mul_of_nonneg_left hX2' hK_gs0))
        (Nat.cast_nonneg (f (graphSize Qd)))
      linarith only [ha]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h2' h3') (Nat.cast_nonneg c_dec)
    linarith only [ht_dec, hmul]
  have hW1_dw : W ≤ W ^ d_w := by simpa using hW_pow 1 (by omega)
  have hCv_W : B_W ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast
    linarith [le_trans (le_max_left B_W B_P) (Nat.le_ceil (max B_W B_P)),
      Nat.cast_nonneg (α := ℝ) c_dec]
  have hCv_P : B_P ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast
    linarith [le_trans (le_max_right B_W B_P) (Nat.le_ceil (max B_W B_P)),
      Nat.cast_nonneg (α := ℝ) c_dec]
  have hCv_c : (c_dec : ℝ) ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max B_W B_P⌉₊]
  push_cast
  have hTmat_X' : (C_mat : ℝ) * (2 : ℝ) ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
      (((encRoutingPlan (buildPlan Qd d Rd φ)).length : ℝ) + 1) ^ D_mat ≤ K_mat * X := by
    exact_mod_cast hTmat_X
  have hsum :
      ((((encPair encCNF encBits (φ, w)).length : ℝ) +
        ((((encCNF φ).length : ℝ) + 1) ^ d_bp +
          (C_mat : ℝ) * (2 : ℝ) ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
            (((encRoutingPlan (buildPlan Qd d Rd φ)).length : ℝ) + 1) ^ D_mat) +
        (encPair encCNF encBits (φ, w)).length) +
      (((encPair encCpHomInstance encBits (matInst, w)).length : ℝ) + 1) ^ d_filt) + (t_val : ℝ) ≤
      B_W * W ^ d_w + B_P * X + (c_dec : ℝ) := by
    have hdistW : B_W * W ^ d_w =
        2 * W ^ d_w + (2 : ℝ) ^ d_filt * W ^ d_w + (c_dec : ℝ) * K_encW * W ^ d_w := by
      dsimp only [B_W]; ring
    have hdistP : B_P * X =
        5 * X + K_mat * X + K_filt * X +
        ((c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f (graphSize Qd) : ℝ) * K_gs) * X := by
      dsimp only [B_P]; ring
    dsimp only [L] at hbp_X
    linarith only [hPW, hL_X, hW1_dw, hbp_X, hTmat_X', hfilt_X, htdec_X, hdistW, hdistP]
  have hfin : B_W * W ^ d_w + B_P * X + (c_dec : ℝ) ≤ (C_v : ℝ) * (W ^ d_w + X) + (C_v : ℝ) := by
    have ha := mul_le_mul_of_nonneg_right hCv_W (by positivity : (0 : ℝ) ≤ W ^ d_w)
    have hb := mul_le_mul_of_nonneg_right hCv_P (by positivity : (0 : ℝ) ≤ X)
    linarith only [ha, hb, hCv_c]
  exact hsum.trans hfin

/-- **Universal Beneš `rETH` Lower Bound (Decider Interface)**:
Let `Q : ℕ → Graph` be a family of graphs such that for every `d ≥ 2`:
- `Q d` admits a `BenesRouter (Q d) d` (`R d`),
- `Q d` has no isolated vertices (`hNoIso d hd`),
- `2 ^ d ≤ |V(Q d)| ≤ C_V * d * 2 ^ d`.

If there exist `f : ℕ → ℕ` and a uniform encoding-exponent `d_enc : ℕ` such that for every `ε > 0`
and every `d ≥ 2`, there is a decider `dec : CpHomInstance → Bool` deciding
`Odd (colHomCount (Q d, id) x)` on valid surjective `(Q d)`-coloured instances `x` in time
`O((|encCpHomInstance x| + 1)^{d_enc} +`
`   f(|Q d|) · (|x.host| + 2)^{ε · |V(Q d)| / max(1, log |V(Q d)|)})`,
then `rETH` fails. -/
theorem rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes_dec
    (Q : ℕ → Graph) (R : ∀ d : ℕ, 2 ≤ d → BenesRouter (Q d) d)
    (hNoIso : ∀ d : ℕ, 2 ≤ d → NoIsolated (Q d).induced)
    {C_V : ℕ} (hCV : 1 ≤ C_V)
    (hV_lo : ∀ d : ℕ, 2 ≤ d → 2 ^ d ≤ (Q d).distinctVertices.length)
    (hV_hi : ∀ d : ℕ, 2 ≤ d → (Q d).distinctVertices.length ≤ C_V * d * 2 ^ d)
    (𝒬 : Set Graph) (hQ : ∀ d : ℕ, 2 ≤ d → Q d ∈ 𝒬)
    (f : ℕ → ℕ) (d_enc : ℕ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, 2 ≤ d →
      ∃ (dec : CpHomInstanceOn 𝒬 → Bool) (t_dec : CpHomInstanceOn 𝒬 → ℕ) (c_dec : ℕ),
        ComputableInO dec (encCpHomInstanceOn 𝒬) encBool t_dec t_dec ∧
        (∀ x : CpHomInstanceOn 𝒬, x.1.pattern = Q d →
          (x ∈ ParityCpHom 𝒬 ↔ dec x = true)) ∧
        (∀ x : CpHomInstanceOn 𝒬, x.1.pattern = Q d →
          (t_dec x : ℝ) ≤ (c_dec : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1) ^ d_enc +
            (c_dec : ℝ) * (f (graphSize (Q d)) : ℝ) *
              ((graphSize x.1.host + 2 : ℕ) : ℝ) ^
                (ε * (((Q d).distinctVertices.length : ℝ) /
                  max 1 (Real.log ((Q d).distinctVertices.length : ℝ)))) +
            (c_dec : ℝ)))
    (hrETH : rETH) : False := by
  -- Universal (d-independent!) materialization, filter, and seed-length degrees
  obtain ⟨C_mat, D_mat, hmat_O⟩ := exists_computableInO_materializePlan_pow
  obtain ⟨d_filt, _, hfilt_deg⟩ := computableInPolyTime_filterCpHomByBits.exists_degree
  obtain ⟨c_filt_len, -, hfilt_len⟩ := hfilt_deg.inO
  obtain ⟨C_ℓ0, D_ℓ0, hℓ_param⟩ := exists_computableInO_benesSeed
  let d_w : ℕ := max 1 (max d_filt (d_filt * d_enc))
  -- Apply `not_rETH_of_rp_threeSAT_length`
  refine not_rETH_of_rp_threeSAT_length d_w (fun δ hδ => ?_) hrETH
  -- Choose `d ≥ 2` large enough so all exponential rates `12 * (...) / 2^d ≤ δ`
  let M_scale : ℕ :=
    24 * (D_mat + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1)
  let N_req : ℕ := max 4 (⌈(M_scale : ℝ) / δ⌉₊ + 1)
  let d : ℕ := max 2 (Nat.clog 2 N_req)
  have hd : 2 ≤ d := le_max_left 2 _
  set N : ℕ := 2 ^ d
  have hN_ge_req : N_req ≤ N := by
    calc N_req ≤ 2 ^ Nat.clog 2 N_req := Nat.le_pow_clog (by decide) N_req
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (le_max_right 2 _)
  have hN_pos : 0 < N := Nat.two_pow_pos d
  have hN_real : (M_scale : ℝ) / δ < (N : ℝ) := by
    have h1 : ⌈(M_scale : ℝ) / δ⌉₊ + 1 ≤ N := (le_max_right 4 _).trans hN_ge_req
    have h2 : (M_scale : ℝ) / δ ≤ (⌈(M_scale : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈(M_scale : ℝ) / δ⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hrate : ∀ A : ℕ, 12 * A ≤ M_scale → (12 * (A : ℝ)) / (N : ℝ) ≤ δ := fun A hA => by
    rw [div_le_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < N)]
    have h1 : (M_scale : ℝ) < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hN_real; linarith
    have h2 : (12 * (A : ℝ)) ≤ (M_scale : ℝ) := by exact_mod_cast hA
    linarith
  have hpos1 : 1 ≤ D_mat + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hpos2 : 1 ≤ d_filt + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hpos3 : 1 ≤ d_enc + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hpos4 : 1 ≤ D_ℓ0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hM_ge : ∀ a₁ a₂ a₃ a₄ : ℕ,
      a₁ ≤ D_mat + 1 → a₂ ≤ d_filt + 1 → a₃ ≤ d_enc + 1 → a₄ ≤ D_ℓ0 + 1 →
      12 * (a₁ * a₂ * a₃ * a₄) ≤ M_scale := fun a₁ a₂ a₃ a₄ h1 h2 h3 h4 => by
    have hprod : a₁ * a₂ * a₃ * a₄ ≤
        (D_mat + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    dsimp only [M_scale]
    calc 12 * (a₁ * a₂ * a₃ * a₄)
        ≤ 24 * ((D_mat + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1)) :=
          Nat.mul_le_mul (by decide) hprod
      _ = 24 * (D_mat + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1) := by ring
  have hrate_1 : (12 : ℝ) / (N : ℝ) ≤ δ := by
    simpa using hrate 1 (by simpa using hM_ge 1 1 1 1 hpos1 hpos2 hpos3 hpos4)
  have hrate_Dmat : (12 * (D_mat : ℝ)) / (N : ℝ) ≤ δ := hrate D_mat (by
    simpa using hM_ge D_mat 1 1 1 (Nat.le_succ _) hpos2 hpos3 hpos4)
  have hrate_Dℓ : (12 * (D_ℓ0 : ℝ)) / (N : ℝ) ≤ δ := hrate D_ℓ0 (by
    simpa using hM_ge 1 1 1 D_ℓ0 hpos1 hpos2 hpos3 (Nat.le_succ _))
  have hrate_filt : (12 * ((D_mat * d_filt : ℕ) : ℝ)) / (N : ℝ) ≤ δ := hrate (D_mat * d_filt) (by
    simpa using hM_ge D_mat d_filt 1 1 (Nat.le_succ _) (Nat.le_succ _) hpos3 hpos4)
  have hrate_enc : (12 * ((D_mat * d_filt * d_enc : ℕ) : ℝ)) / (N : ℝ) ≤ δ :=
    hrate (D_mat * d_filt * d_enc) (by
      simpa using hM_ge D_mat d_filt d_enc 1
        (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) hpos4)
  -- Fix `Qd := Q d`, `Rd := R d`, and choose `ε` so `ε * (24 * C_V / log 2) ≤ δ`
  set Qd := Q d
  set Rd := R d hd
  set VQ := Qd.distinctVertices.length
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε : ℝ := δ * Real.log 2 / (24 * (C_V : ℝ))
  have hε_pos : 0 < ε := by
    have hCV_pos : (0 : ℝ) < (C_V : ℝ) := by exact_mod_cast hCV
    positivity
  obtain ⟨dec, t_dec, c_dec, hdec_O, hdec_iff, ht_dec⟩ := hdec ε hε_pos d hd
  -- Polynomial degree & length bound for `buildPlan Qd d Rd` (may depend on `d`!)
  obtain ⟨d_bp, _, hbp_deg⟩ := (computableInPolyTime_buildPlan Qd d Rd).exists_degree
  obtain ⟨c_bp_len, -, hbp_len⟩ := hbp_deg.inO
  -- Seed length `ℓ m := VQ * (2 ^ (12 * m / N + 3) + 1)`
  let ℓ : ℕ → ℕ := fun m => VQ * (2 ^ (12 * m / N + 3) + 1)
  have hℓ_mono : Monotone ℓ := fun a b hab => by
    dsimp only [ℓ]
    refine Nat.mul_le_mul_left VQ (Nat.add_le_add_right ?_ 1)
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 12 hab)) 3)
  have hℓ_le : ∀ m : ℕ, (ℓ m : ℝ) ≤ ((16 * VQ : ℕ) : ℝ) * (2 : ℝ) ^ (δ * (m : ℝ)) := fun m => by
    have h2 := two_pow_div_add_three_le (D := 1) hN_pos m
    simp only [one_mul, mul_one, Nat.cast_one] at h2
    have h2' : ((2 ^ (12 * m / N + 3) : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ (δ * (m : ℝ)) :=
      h2.trans (by
        have hexp : (12 : ℝ) / (N : ℝ) * (m : ℝ) ≤ δ * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hrate_1 (Nat.cast_nonneg m)
        have h23 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
        rw [h23]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num))
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [ℓ]
    push_cast
    have hsum : (2 : ℝ) ^ (12 * m / N + 3) + 1 ≤ 16 * (2 : ℝ) ^ (δ * (m : ℝ)) := by
      have : (2 : ℝ) ^ (12 * m / N + 3) ≤ 8 * (2 : ℝ) ^ (δ * (m : ℝ)) := by exact_mod_cast h2'
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) VQ)
    linarith
  have hprep_ℓ : ComputableInO (fun m : ℕ => ((VQ, N), m)) encUnary
      (encPair (encPair encUnary encUnary) encUnary)
      (fun m => (encUnary m).length + (encUnary m).length)
      (fun m => (encUnary m).length + (encUnary m).length) :=
    (ComputableInO.const (VQ, N)).prod ComputableInO.id'
  have hℓ_O := hℓ_param.comp hprep_ℓ
  let L_pair_u : ℕ := 2 * (2 * VQ + 1 + N) + 2
  have hTℓ_le : ∀ m : ℕ,
      ((((encUnary m).length + (encUnary m).length) +
        C_ℓ0 * 2 ^ (D_ℓ0 * (12 * m / N + 3)) *
          ((encPair (encPair encUnary encUnary) encUnary ((VQ, N), m)).length + 1) ^ D_ℓ0 : ℕ) :
        ℝ) ≤
      ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) +
        ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0 : ℕ) : ℝ) := fun m =>
    benes_Tℓ_le_aux hN_pos hδ hrate_Dℓ m
  -- Define verifier `V (φ, w) := dec (mkInstOn φ w)`
  let encPW := encPair encCNF encBits
  let matInst : CNF ℕ → CpHomInstance := fun φ =>
    let plan := buildPlan Qd d Rd φ
    materializePlan plan (2 ^ plan.rounds)
  have hmat_pat : ∀ φ, (matInst φ).pattern = Qd := fun φ => buildPlan_pattern Qd d Rd φ
  have hmat_valid : ∀ φ, (matInst φ).IsValidSurjective := fun φ =>
    materializePlan_validSurjective (buildPlan Qd d Rd φ) _
  let mkInstOn : CNF ℕ × List Bool → CpHomInstanceOn 𝒬 := fun p =>
    ⟨filterCpHomByBits (matInst p.1) p.2,
      by rw [filterCpHomByBits_pattern, hmat_pat]; exact hQ d hd,
      filterCpHomByBits_validSurjective (hmat_valid p.1) p.2⟩
  let V : CNF ℕ × List Bool → Bool := fun p => dec (mkInstOn p)
  have hfst : ComputableInO (fun p : CNF ℕ × List Bool => p.1) encPW encCNF
      (fun p => (encPW p).length) (fun p => (encPW p).length) :=
    ComputableInO.id'.fst'
  have hsnd : ComputableInO (fun p : CNF ℕ × List Bool => p.2) encPW encBits
      (fun p => (encPW p).length) (fun p => (encPW p).length) :=
    ComputableInO.id'.snd'
  have hmat_comp := hmat_O.comp hbp_deg.inO
  have hfg := hfilt_deg.inO.comp ((hmat_comp.comp hfst).prod hsnd)
  have hfg_on : ComputableInO mkInstOn encPW (encCpHomInstanceOn 𝒬) _ _ :=
    hfg.of_enc_eq fun _ => rfl
  have hV_comp := hdec_O.comp hfg_on
  -- Extract explicit output-length bound for `hmat_comp`
  obtain ⟨c_mat_len, -, hmat_len_raw⟩ := hmat_comp
  -- Uniform polynomial & exponential bounds on intermediate sizes
  let K_bp : ℝ := (c_bp_len : ℝ) + (c_bp_len : ℝ) + 1
  have hbp_len_r : ∀ φ : CNF ℕ,
      ((encRoutingPlan (buildPlan Qd d Rd φ)).length : ℝ) + 1 ≤
        K_bp * (((encCNF φ).length : ℝ) + 1) ^ d_bp := fun φ => by
    have h1 := hbp_len φ
    have hle : ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1 : ℝ) ≤
        ((c_bp_len * (((encCNF φ).length + 1) ^ d_bp + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right h1 1
    have hpow1 : (1 : ℝ) ≤ (((encCNF φ).length : ℝ) + 1) ^ d_bp :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encCNF φ).length])
    push_cast at hle
    dsimp only [K_bp]; nlinarith
  let K_mat : ℝ := (C_mat : ℝ) * (2 : ℝ) ^ (3 * D_mat) * K_bp ^ D_mat
  have hTmat_le : ∀ φ : CNF ℕ,
      ((C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
          ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat : ℕ) : ℝ) ≤
        K_mat * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat)) := fun φ => by
    have hr_le : (buildPlan Qd d Rd φ).rounds ≤ 12 * φ.length / N + 3 :=
      buildPlan_rounds_le Qd d Rd φ
    have h2 : ((2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (3 * D_mat) * (2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) := by
      have hm : 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) ≤
          2 ^ (D_mat * (12 * φ.length / N + 3)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D_mat hr_le)
      exact (by exact_mod_cast hm : ((2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) : ℕ) : ℝ) ≤
        ((2 ^ (D_mat * (12 * φ.length / N + 3)) : ℕ) : ℝ)).trans
        (two_pow_div_add_three_le (D := D_mat) hN_pos φ.length)
    have hbp_p : (((encRoutingPlan (buildPlan Qd d Rd φ)).length : ℝ) + 1) ^ D_mat ≤
        K_bp ^ D_mat * (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat) := by
      have hp := pow_le_pow_left₀ (by positivity) (hbp_len_r φ) D_mat
      rw [mul_pow, ← pow_mul] at hp; exact hp
    push_cast
    calc (C_mat : ℝ) * (2 : ℝ) ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
            (((encRoutingPlan (buildPlan Qd d Rd φ)).length : ℝ) + 1) ^ D_mat
        ≤ (C_mat : ℝ) * ((2 : ℝ) ^ (3 * D_mat) *
            (2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ))) *
            (K_bp ^ D_mat * (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat)) := by
          gcongr
          exact_mod_cast h2
      _ = K_mat * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
            (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat)) := by dsimp only [K_mat]; ring
  let d_m : ℕ := max d_bp (d_bp * D_mat)
  let K_ml : ℝ := (c_mat_len : ℝ) * (1 + K_mat + 1) + 1
  have hmat_len : ∀ φ : CNF ℕ,
      ((encCpHomInstance (matInst φ)).length : ℝ) + 1 ≤
        K_ml * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ d_m) := fun φ => by
    have h1 := hmat_len_raw φ
    have h2 := hTmat_le φ
    have hL1 : (1 : ℝ) ≤ ((encCNF φ).length : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (encCNF φ).length]
    have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
        (((encCNF φ).length : ℝ) + 1) ^ d_m :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) (by positivity)) (one_le_pow₀ hL1)
    have hbp_le : (((encCNF φ).length : ℝ) + 1) ^ d_bp ≤
        (2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ d_m :=
      (pow_le_pow_right₀ hL1 (le_max_left _ _)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
    have hm_le : (((encCNF φ).length : ℝ) + 1) ^ (d_bp * D_mat) ≤
        (((encCNF φ).length : ℝ) + 1) ^ d_m :=
      pow_le_pow_right₀ hL1 (le_max_right _ _)
    have hraw : ((encCpHomInstance (matInst φ)).length : ℝ) ≤
        (c_mat_len : ℝ) * ((((encCNF φ).length : ℝ) + 1) ^ d_bp +
          ((C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
            ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat : ℕ) : ℝ)) +
        (c_mat_len : ℝ) := by
      have h1r : ((encCpHomInstance (matInst φ)).length : ℝ) ≤
          ((c_mat_len * (((encCNF φ).length + 1) ^ d_bp +
            C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
              ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat) + c_mat_len : ℕ) : ℝ) :=
        by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    have h2' : ((C_mat * 2 ^ (D_mat * (buildPlan Qd d Rd φ).rounds) *
          ((encRoutingPlan (buildPlan Qd d Rd φ)).length + 1) ^ D_mat : ℕ) : ℝ) ≤
        K_mat * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ d_m) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm_le (by positivity)) (by positivity))
    dsimp only [K_ml]
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add hbp_le h2') (Nat.cast_nonneg (α := ℝ) c_mat_len)
    nlinarith
  let K_filt : ℝ := (2 : ℝ) ^ d_filt * (2 * K_ml) ^ d_filt
  have hfilt_pow : ∀ φ w,
      (((encPair encCpHomInstance encBits (matInst φ, w)).length : ℝ) + 1) ^ d_filt ≤
        (2 : ℝ) ^ d_filt * ((w.length : ℝ) + 1) ^ d_filt +
        K_filt * ((2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ (d_m * d_filt)) := fun φ w => by
    have hpair : ((encPair encCpHomInstance encBits (matInst φ, w)).length : ℝ) + 1 ≤
        ((w.length : ℝ) + 1) +
        (2 * K_ml) * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ d_m) := by
      have h := length_encPair (matInst φ, w) (enc₁ := encCpHomInstance) (enc₂ := encBits)
      simp only [encBits, Function.Embedding.refl_apply] at h ⊢
      rw [h]; push_cast
      linarith [hmat_len φ]
    have hpow := pow_le_pow_left₀ (by positivity) hpair d_filt
    have hsplit := add_pow_le_two_pow (a := (w.length : ℝ) + 1)
      (b := (2 * K_ml) * ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
        (((encCNF φ).length : ℝ) + 1) ^ d_m)) (by positivity) (by positivity) d_filt
    have hpow2 :
        ((2 : ℝ) ^ ((12 * (D_mat : ℝ) / (N : ℝ)) * (φ.length : ℝ))) ^ d_filt =
        (2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hterm := hpow.trans hsplit
    simp only [mul_pow, ← pow_mul, hpow2] at hterm
    have hK_f : K_filt = (2 : ℝ) ^ d_filt * ((2 : ℝ) ^ d_filt * K_ml ^ d_filt) := by
      dsimp only [K_filt]; rw [mul_pow]
    rw [hK_f]; linarith
  let K_fe_c : ℝ := 2 * (c_filt_len : ℝ) + 1
  let K_encW : ℝ := (2 : ℝ) ^ d_enc * (K_fe_c * (2 : ℝ) ^ d_filt) ^ d_enc
  let K_encP : ℝ := (2 : ℝ) ^ d_enc * (K_fe_c * K_filt) ^ d_enc
  have hfilt_enc_pow : ∀ φ w,
      (((encCpHomInstance (filterCpHomByBits (matInst φ) w)).length : ℝ) + 1) ^ d_enc ≤
        K_encW * ((w.length : ℝ) + 1) ^ (d_filt * d_enc) +
        K_encP * ((2 : ℝ) ^ ((12 * ((D_mat * d_filt * d_enc : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ (d_m * d_filt * d_enc)) := fun φ w => by
    have h1 : ((encCpHomInstance (filterCpHomByBits (matInst φ) w)).length : ℝ) + 1 ≤
        K_fe_c * (((encPair encCpHomInstance encBits (matInst φ, w)).length : ℝ) + 1) ^ d_filt := by
      have hle : ((encCpHomInstance (filterCpHomByBits (matInst φ) w)).length + 1 : ℝ) ≤
          ((c_filt_len * (((encPair encCpHomInstance encBits (matInst φ, w)).length + 1) ^
            d_filt + 1) + 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.add_le_add_right (hfilt_len (matInst φ, w)) 1
      have hpow1 : (1 : ℝ) ≤
          (((encPair encCpHomInstance encBits (matInst φ, w)).length : ℝ) + 1) ^ d_filt :=
        one_le_pow₀ (by
          have hnn : (0 : ℝ) ≤ (encPair encCpHomInstance encBits (matInst φ, w)).length :=
            Nat.cast_nonneg _
          linarith)
      push_cast at hle; dsimp only [K_fe_c]; nlinarith
    have h2 : ((encCpHomInstance (filterCpHomByBits (matInst φ) w)).length : ℝ) + 1 ≤
        (K_fe_c * (2 : ℝ) ^ d_filt) * ((w.length : ℝ) + 1) ^ d_filt +
        (K_fe_c * K_filt) *
          ((2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
            (((encCNF φ).length : ℝ) + 1) ^ (d_m * d_filt)) := by
      have hm := mul_le_mul_of_nonneg_left (hfilt_pow φ w) (by positivity : 0 ≤ K_fe_c)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) h2 d_enc
    have hsplit := add_pow_le_two_pow
      (a := (K_fe_c * (2 : ℝ) ^ d_filt) * ((w.length : ℝ) + 1) ^ d_filt)
      (b := (K_fe_c * K_filt) *
        ((2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) *
          (((encCNF φ).length : ℝ) + 1) ^ (d_m * d_filt)))
      (by positivity) (by positivity) d_enc
    have hpow2 :
        ((2 : ℝ) ^ ((12 * ((D_mat * d_filt : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ))) ^ d_enc =
        (2 : ℝ) ^ ((12 * ((D_mat * d_filt * d_enc : ℕ) : ℝ) / (N : ℝ)) * (φ.length : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hterm := hpow.trans hsplit
    simp only [mul_pow, ← pow_mul, hpow2] at hterm
    have hK_W : K_encW = (2 : ℝ) ^ d_enc * (K_fe_c ^ d_enc * (2 : ℝ) ^ (d_filt * d_enc)) := by
      dsimp only [K_encW]; rw [mul_pow, ← pow_mul]
    have hK_P : K_encP = (2 : ℝ) ^ d_enc * (K_fe_c ^ d_enc * K_filt ^ d_enc) := by
      dsimp only [K_encP]; rw [mul_pow]
    rw [hK_W, hK_P]
    linarith
  -- Bound `(graphSize (filterCpHomByBits (matInst φ) w).host + 2)^{ε * μ}`
  let μR : ℝ := (VQ : ℝ) / max 1 (Real.log (VQ : ℝ))
  have hμR_nonneg : 0 ≤ μR := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hμR_le : μR ≤ ((C_V : ℝ) / Real.log 2) * (N : ℝ) := by
    simpa [μR, VQ, Qd, N] using log_ratio_le_of_benes hd hCV (hV_lo d hd) (hV_hi d hd)
  let B_gs : ℝ := (600 * (VQ + 1) ^ 2 : ℕ)
  let K_gs : ℝ := B_gs ^ (ε * μR)
  have hεμ_le : ε * μR ≤ δ * (N : ℝ) / 24 := by
    have hCV_pos : (0 : ℝ) < (C_V : ℝ) := by exact_mod_cast hCV
    have hmul := mul_le_mul_of_nonneg_left hμR_le hε_pos.le
    have heq : ε * (((C_V : ℝ) / Real.log 2) * (N : ℝ)) = δ * (N : ℝ) / 24 := by
      dsimp only [ε]; field_simp [hlog2_pos.ne', hCV_pos.ne']
    linarith only [hmul, heq]
  have hgs_pow : ∀ φ w,
      ((graphSize (filterCpHomByBits (matInst φ) w).host + 2 : ℕ) : ℝ) ^ (ε * μR) ≤
        K_gs * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := fun φ w =>
    benes_gs_pow_aux Rd hε_pos hμR_nonneg hεμ_le φ w
  -- Assemble final constants for `not_rETH_of_rp_threeSAT_length`
  let e_ℓ : ℕ := max 1 D_ℓ0
  let C_ℓ : ℕ := max (16 * VQ) (2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0)
  let e_v : ℕ := max 1 (max d_bp (max (d_bp * D_mat)
    (max (d_m * d_filt) (d_m * d_filt * d_enc))))
  let B_W : ℝ := 2 + (2 : ℝ) ^ d_filt + (c_dec : ℝ) * K_encW
  let B_P : ℝ := 5 + K_mat + K_filt +
    (c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f (graphSize Qd) : ℝ) * K_gs
  let C_v : ℕ := ⌈max B_W B_P⌉₊ + c_dec + 1
  let ε_err : ℝ := 1 - (1 / 2 : ℝ) ^ VQ
  have hVQ_ge1 : 1 ≤ VQ := Nat.one_le_two_pow.trans (hV_lo d hd)
  have h2pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ VQ := by positivity
  have h2pow_le : (1 / 2 : ℝ) ^ VQ ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ VQ ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hVQ_ge1
      _ = 1 / 2 := pow_one _
  refine ⟨ε_err, by dsimp only [ε_err]; linarith, by dsimp only [ε_err]; linarith,
    ℓ, V, _, _, _, _, C_ℓ, C_v, e_ℓ, e_v, hℓ_mono, ?_, hℓ_O, ?_, hV_comp, ?_, fun _ _ => le_rfl,
    ?_, ?_, ?_⟩
  · intro m
    exact (hℓ_le m).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_left (16 * VQ) _) (by positivity))
  · intro m
    have hC : ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * L_pair_u ^ D_ℓ0 : ℕ) : ℝ) ≤ (C_ℓ : ℝ) := by
      exact_mod_cast le_max_right (16 * VQ) _
    have h1 := hTℓ_le m
    dsimp only [e_ℓ]
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (δ * (m : ℝ)))
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (max 1 D_ℓ0))]
  · intro φ w
    have hpat_mk : (mkInstOn (φ, w)).1.pattern = Qd := by
      simp [mkInstOn, filterCpHomByBits_pattern, hmat_pat]
    dsimp only [Function.comp_apply, encPW]
    exact benes_verifier_time_aux Rd hδ.le (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hrate_Dmat hrate_filt hrate_enc φ w
      (hTmat_le φ) (hfilt_pow φ w) (hfilt_enc_pow φ w) (hgs_pow φ w)
      (ht_dec (mkInstOn (φ, w)) hpat_mk)
  · -- Prefix independence: `V (φ, u ++ rest) = V (φ, u)` when `u.length = ℓ φ.length`
    intro φ u rest hu
    dsimp only [V]
    have hlen : (matInst φ).host.distinctVertices.length ≤ u.length := by
      rw [hu]
      have h1 := materializePlan_distinctVertices_length_le (buildPlan Qd d Rd φ)
        (2 ^ (buildPlan Qd d Rd φ).rounds)
      have hr := buildPlan_rounds_le Qd d Rd φ
      have h2 : 2 ^ (buildPlan Qd d Rd φ).rounds ≤ 2 ^ (12 * φ.length / N + 3) :=
        Nat.pow_le_pow_right (by decide) hr
      have hpat := buildPlan_pattern Qd d Rd φ
      dsimp only [matInst, ℓ, VQ]
      rw [hpat] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1))
    have htake : (u.take (matInst φ).host.distinctVertices.length).length =
        (matInst φ).host.distinctVertices.length := by simp [hlen]
    have hfilt_eq : filterCpHomByBits (matInst φ) (u ++ rest) =
        filterCpHomByBits (matInst φ) u := by
      conv_lhs => rw [← List.take_append_drop (matInst φ).host.distinctVertices.length u,
        List.append_assoc, filterCpHomByBits_prefix _ _ _ htake.ge]
      conv_rhs => rw [← List.take_append_drop (matInst φ).host.distinctVertices.length u,
        filterCpHomByBits_prefix _ _ _ htake.ge]
    exact congrArg dec (Subtype.ext hfilt_eq)
  · -- Soundness on NO-instances
    intro φ hφ w
    dsimp only [V]
    have hunsat : ¬(buildPlan Qd d Rd φ).Satisfiable (2 ^ (buildPlan Qd d Rd φ).rounds) := by
      rwa [buildPlan_satisfiable_iff]
    have hNoIso_mat : NoIsolated (matInst φ).pattern.induced := by
      rw [hmat_pat]; exact hNoIso d hd
    have hzero_mat : colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
        ((matInst φ).toQColoured (hmat_valid φ)) = 0 := by
      by_contra hne
      have hpos : 0 < colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
          ((matInst φ).toQColoured (hmat_valid φ)) := Nat.pos_of_ne_zero hne
      exact hunsat ((colHomCount_materializePlan_pos_iff (buildPlan Qd d Rd φ) _
        (by rw [buildPlan_pattern]; exact hNoIso d hd)).mp hpos)
    have hempty : cpHomIndexFamily (matInst φ) (hmat_valid φ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have hpos := (cpHomIndexFamily_nonempty_iff (matInst φ) (hmat_valid φ)).mp ⟨C, hC⟩
      omega
    have hzero : colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
        ((filterCpHomByBits (matInst φ) w).toQColoured
          (filterCpHomByBits_validSurjective (hmat_valid φ) w)) = 0 := by
      rw [colHomCount_filterCpHomByBits (hmat_valid φ) hNoIso_mat w, hempty]; simp
    have hpat_mk : (mkInstOn (φ, w)).1.pattern = Qd := by
      simp [mkInstOn, filterCpHomByBits_pattern, hmat_pat]
    have hnotP : mkInstOn (φ, w) ∉ ParityCpHom 𝒬 := by
      change ¬Odd (colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
        ((filterCpHomByBits (matInst φ) w).toQColoured _))
      rw [hzero]
      exact Nat.not_odd_zero
    exact Bool.eq_false_iff.mpr fun ht => hnotP ((hdec_iff (mkInstOn (φ, w)) hpat_mk).mpr ht)
  · -- Completeness on YES-instances (via Boolean Möbius Parity Isolation!)
    intro φ hφ
    have hsat : (buildPlan Qd d Rd φ).Satisfiable (2 ^ (buildPlan Qd d Rd φ).rounds) :=
      (buildPlan_satisfiable_iff Qd d Rd φ).mpr hφ
    have hNoIso_mat : NoIsolated (matInst φ).pattern.induced := by
      rw [hmat_pat]; exact hNoIso d hd
    have hpos : 0 < colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
        ((matInst φ).toQColoured (hmat_valid φ)) :=
      (colHomCount_materializePlan_pos_iff (buildPlan Qd d Rd φ) _
        (by rw [buildPlan_pattern]; exact hNoIso d hd)).mpr hsat
    have hne : (cpHomIndexFamily (matInst φ) (hmat_valid φ)).Nonempty :=
      (cpHomIndexFamily_nonempty_iff (matInst φ) (hmat_valid φ)).mpr hpos
    have hunif : ∀ C ∈ cpHomIndexFamily (matInst φ) (hmat_valid φ), C.card = VQ := fun C hC => by
      simpa [hmat_pat, VQ] using cpHomIndexFamily_uniform (matInst φ) (hmat_valid φ) C hC
    have hn_le : (matInst φ).host.distinctVertices.length ≤ ℓ φ.length := by
      have h1 := materializePlan_distinctVertices_length_le (buildPlan Qd d Rd φ)
        (2 ^ (buildPlan Qd d Rd φ).rounds)
      have hr := buildPlan_rounds_le Qd d Rd φ
      have h2 : 2 ^ (buildPlan Qd d Rd φ).rounds ≤ 2 ^ (12 * φ.length / N + 3) :=
        Nat.pow_le_pow_right (by decide) hr
      have hpat := buildPlan_pattern Qd d Rd φ
      dsimp only [matInst, ℓ, VQ]
      rw [hpat] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1))
    exact acceptCount_not_le_of_parityIsolation V φ hn_le
      (cpHomIndexFamily (matInst φ) (hmat_valid φ)) hne hunif
      (fun u hu rest => by
        dsimp only [V]
        exact congrArg dec (Subtype.ext (filterCpHomByBits_prefix _ u rest hu.ge)))
      (fun w => by
        dsimp only [V]
        have hpat_mk : (mkInstOn (φ, List.ofFn w)).1.pattern = Qd := by
          simp [mkInstOn, filterCpHomByBits_pattern, hmat_pat]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hdec_iff (mkInstOn (φ, List.ofFn w)) hpat_mk]
        change Odd (colHomCount (QColouredGraph.id (matInst φ).pattern.induced)
          ((filterCpHomByBits (matInst φ) (List.ofFn w)).toQColoured
            (filterCpHomByBits_validSurjective (hmat_valid φ) (List.ofFn w)))) ↔ _
        rw [colHomCount_filterCpHomByBits (hmat_valid φ) hNoIso_mat (List.ofFn w)]
        refine iff_of_eq (congrArg (fun S : Finset _ => Odd S.card) ?_)
        ext C
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        refine forall₂_congr fun i _ => ?_
        simp [List.getD_eq_getElem?_getD])

/-- **Universal Beneš `rETH` Lower Bound for `⊕cp-Hom(𝒬)`**:
If `𝒬` contains a family `{Q_d}_{d ≥ 2}` with no isolated vertices,
`2^d ≤ |V(Q_d)| ≤ C_V · d · 2^d`, and embedded `BenesRouter (Q_d) d` instances, then assuming
`rETH`, `⊕cp-Hom(𝒬)` cannot be solved in time `f(|Q|) · |G|^{o(|V(Q)| / log |V(Q)|)}`. -/
theorem rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes
    (Q : ℕ → Graph) (R : ∀ d : ℕ, 2 ≤ d → BenesRouter (Q d) d)
    (hNoIso : ∀ d : ℕ, 2 ≤ d → NoIsolated (Q d).induced)
    {C_V : ℕ} (hCV : 1 ≤ C_V)
    (hV_lo : ∀ d : ℕ, 2 ≤ d → 2 ^ d ≤ (Q d).distinctVertices.length)
    (hV_hi : ∀ d : ℕ, 2 ≤ d → (Q d).distinctVertices.length ≤ C_V * d * 2 ^ d)
    (𝒬 : Set Graph) (hQ : ∀ d : ℕ, 2 ≤ d → Q d ∈ 𝒬) (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encCpHomInstanceOn 𝒬) (ParityCpHom 𝒬)
      (paramCpHom 𝒬) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) := by
  rintro ⟨f, hsub⟩
  refine rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes_dec
    Q R hNoIso hCV hV_lo hV_hi 𝒬 hQ f 0 (fun ε hε d hd => ?_) hrETH
  obtain ⟨dec, t_dec, c_dec, hdec_O, hdec_iff, ht_dec⟩ :=
    DecidableInTimeO.exists_computableInO (hsub ε hε)
  refine ⟨dec, t_dec, c_dec, hdec_O, fun x _ => hdec_iff x, fun x hx => ?_⟩
  have ht := ht_dec x
  simp only [paramCpHom_def, hx] at ht
  have hnonneg : (0 : ℝ) ≤ (c_dec : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1) ^ 0 := by
    positivity
  linarith

private theorem noIsolated_of_regular {H : Graph} {r : ℕ} (hr : 1 ≤ r)
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = r) :
    NoIsolated H.induced := by
  classical
  intro v
  have hcard : 0 < (H.induced.neighborFinset v).card := by
    rw [← SimpleGraph.degree, hreg v]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  exact ⟨w, (SimpleGraph.mem_neighborFinset H.induced v w).mp hw⟩

/-- **Fine-grained `rETH` lower bound for `⊕cp-Hom` on 1-subdivided wrapped Beneš networks**
(used in §3.2 for `P_2`-packings). -/
theorem rETH_not_solvableInSubLogExpTime_parityCpHom_subdivWBenes
    (𝒬 : Set Graph) (hQ : ∀ d : ℕ, 2 ≤ d → subdivGraph (wBenes d) ∈ 𝒬) (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encCpHomInstanceOn 𝒬) (ParityCpHom 𝒬)
      (paramCpHom 𝒬) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) :=
  rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes
    (fun d => subdivGraph (wBenes d))
    (fun d hd => benesRouter_subdivWBenes hd)
    (fun d hd => subdivGraph_noIsolated (noIsolated_of_regular (r := 4) (by decide)
      (wBenes_degree hd)))
    (C_V := 6) (by decide)
    (fun d hd => by
      rw [subdivWBenes_distinctVertices_length hd]
      have : 1 ≤ 6 * d := by omega
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by rw [subdivWBenes_distinctVertices_length hd])
    𝒬 hQ hrETH

/-- **Fine-grained `rETH` lower bound for `⊕cp-Hom` on line graphs of cubic Beneš networks**
(used in §3.1 for triangle packings). -/
theorem rETH_not_solvableInSubLogExpTime_parityCpHom_lineCBBenes
    (𝒬 : Set Graph) (hQ : ∀ d : ℕ, 2 ≤ d → lineGraph (cbBenes d) ∈ 𝒬) (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encCpHomInstanceOn 𝒬) (ParityCpHom 𝒬)
      (paramCpHom 𝒬) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) :=
  rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes
    (fun d => lineGraph (cbBenes d))
    (fun d hd => benesRouter_lineCBBenes hd)
    (fun d hd => lineGraph_noIsolated_of_regular (r := 3) (by decide) (cbBenes_degree hd))
    (C_V := 6) (by decide)
    (fun d hd => by
      rw [lineCBBenes_distinctVertices_length hd]
      have : 1 ≤ 6 * d := by omega
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by rw [lineCBBenes_distinctVertices_length hd])
    𝒬 hQ hrETH

end Papers.arxiv_2301_01696
