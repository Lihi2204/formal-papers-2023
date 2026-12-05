module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.Pumping
public import Papers.arxiv_2302_13116.FiniteMonoids
import Mathlib.Tactic.Ring

/-!
# Quasi-Aperiodicity for Visibly Pushdown Languages

This module formalizes Section 4.4 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

## Main definitions

* `contextOfLengths`: $\mathrm{ExtMon}(\Sigma^\triangle)^{k,l}$
* `IsQuasiAperiodicExtHom`, `IsQuasiAperiodicVPL`: quasi-aperiodicity of
  $\mathrm{Ext}$-algebra morphisms

## Main results

* `quasiCounterfree_iff_isQuasiAperiodicVPL`: Proposition `prop quasi-counterfree`
-/

public section

namespace Papers.arxiv_2302_13116

/-- The set of contexts $\mathrm{ExtMon}(\Sigma^\triangle)^{k,l}$ of fixed left length `k` and
right length `l`. -/
@[expose] def contextOfLengths {α : Type*} (V : VPAlphabet α) (k l : ℕ) : Set (Context V) :=
  { c | c.left.length = k ∧ c.right.length = l }

/-- An $\mathrm{Ext}$-algebra morphism `f : FreeExtHom V E` is **quasi-aperiodic** if for all
`k, l : ℕ`, every group contained in `f.toFunO '' contextOfLengths V k l` is trivial. -/
@[expose] def IsQuasiAperiodicExtHom {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) : Prop :=
  ∀ k l : ℕ, IsAperiodicSubset (f.toFunO '' contextOfLengths V k l)

/-- A VPL $L \subseteq \Sigma^\triangle$ is **quasi-aperiodic** if its syntactic morphism
$(\varphi_L, \psi_L)$ is quasi-aperiodic. -/
@[expose] def IsQuasiAperiodicVPL {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  IsQuasiAperiodicExtHom (syntacticHom V L)

theorem isQuasiAperiodicVPL_iff {α : Type*} {V : VPAlphabet α} {L : Language α} :
    IsQuasiAperiodicVPL V L ↔
      ∀ k l : ℕ, ∀ S : Set (syntacticExtAlgebra V L).O,
        S ⊆ (syntacticHom V L).toFunO '' contextOfLengths V k l →
        IsGroupSubset S → S.Subsingleton := Iff.rfl

/-- Proposition `prop quasi-counterfree`: a VPL $L \subseteq \Sigma^\triangle$ is
quasi-counterfree if and only if its syntactic morphism $(\varphi_L, \psi_L)$ is
quasi-aperiodic. -/
theorem quasiCounterfree_iff_isQuasiAperiodicVPL {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (hvpl : IsVPL V L) :
    QuasiCounterfree V L ↔ IsQuasiAperiodicVPL V L := by
  classical
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let ψ := (syntacticHom V L).toFunO
  have hψ_iff : ∀ c₁ c₂ : Context V, ψ c₁ = ψ c₂ ↔ contextEquiv V L c₁ c₂ :=
    fun _ _ => contextEquiv_iff_syntacticHom_eq.symm
  constructor
  · intro hqcf k l G hGsub hGgrp
    by_contra hnt
    push Not at hnt
    obtain ⟨g₁, hg₁, g₂, hg₂, hne12⟩ := hnt
    obtain ⟨g₀, hg₀, hmul, hid, hinv⟩ := hGgrp
    have hex_ne : ∃ g ∈ G, g ≠ g₀ := by
      by_cases h1 : g₁ = g₀
      · exact ⟨g₂, hg₂, fun h2 => hne12 (h1.trans h2.symm)⟩
      · exact ⟨g₁, hg₁, h1⟩
    obtain ⟨g, hgG, hgne⟩ := hex_ne
    obtain ⟨σ, ⟨hσl, hσr⟩, hψσ⟩ := hGsub hgG
    have hg_pow_mem : ∀ n : ℕ, 0 < n → g ^ n ∈ G :=
      pow_mem_subsemigroup hmul hgG
    have hpow_ne : ∀ n : ℕ, ψ (σ ^ n) ≠ ψ (σ ^ (n + 1)) := by
      intro n hEq
      rw [map_pow, map_pow, hψσ] at hEq
      cases n with
      | zero =>
        simp only [pow_zero, zero_add, pow_one] at hEq
        have : g = g₀ := by
          have h1 := (hid g hgG).1
          rw [← hEq, mul_one] at h1
          exact hEq.symm.trans h1.symm
        exact hgne this
      | succ n =>
        have hgn : g ^ (n + 1) ∈ G := hg_pow_mem (n + 1) (Nat.succ_pos n)
        obtain ⟨z, hzG, _, hz2⟩ := hinv (g ^ (n + 1)) hgn
        have hmul_z := congrArg (z * ·) hEq
        rw [hz2, pow_succ, ← mul_assoc, hz2, (hid g hgG).1] at hmul_z
        exact hgne hmul_z.symm
    obtain ⟨τ, ⟨hτl, hτr⟩, hψτ⟩ := hGsub (hmul g hgG g hgG)
    rcases hqcf σ with ⟨n, hn⟩ | hno
    · exact hpow_ne n ((hψ_iff _ _).mpr hn)
    · exact hno τ (hτl.trans hσl.symm) (hτr.trans hσr.symm)
        ((hψ_iff _ _).mp (by rw [map_mul, hψσ, hψτ]))
  · intro hqa
    by_contra hnot
    rw [quasiCounterfree_iff] at hnot
    push Not at hnot
    obtain ⟨σ, hneq, τ, hτl, hτr, hτeq⟩ := hnot
    have hψ_neq : ∀ n : ℕ, ψ (σ ^ n) ≠ ψ (σ ^ (n + 1)) :=
      fun n h => hneq n ((hψ_iff _ _).mp h)
    have hψ_τ : ψ τ = ψ σ * ψ σ := by
      rw [← map_mul]; exact (hψ_iff _ _).mpr hτeq
    let a := ψ σ
    let ω := monoidOmega (syntacticExtAlgebra V L).O
    have hω_pos : 0 < ω := monoidOmega_pos _
    have hω_idem : a ^ ω * a ^ ω = a ^ ω := pow_monoidOmega_mul_self a
    have hex_t : ∃ t : ℕ, 0 < t ∧ a ^ (ω + t) = a ^ ω :=
      ⟨ω, hω_pos, by rw [pow_add, hω_idem]⟩
    let t := Nat.find hex_t
    have ht_pos : 0 < t := (Nat.find_spec hex_t).1
    have ht_eq : a ^ (ω + t) = a ^ ω := (Nat.find_spec hex_t).2
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt
      have ht1 : t = 1 := by omega
      rw [ht1] at ht_eq
      exact hψ_neq ω (by simp only [map_pow]; exact ht_eq.symm)
    let G : Set (syntacticExtAlgebra V L).O := { x | ∃ i < t, x = a ^ (ω + i) }
    have hpow_mod : ∀ k : ℕ, a ^ (ω + k) = a ^ (ω + k % t) := by
      intro k
      have hdiv : ∀ q : ℕ, a ^ (ω + q * t + k % t) = a ^ (ω + k % t) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          calc a ^ (ω + (q + 1) * t + k % t)
              = a ^ (ω + t + q * t + k % t) := by congr 1; ring
            _ = a ^ (ω + t) * a ^ (q * t + k % t) := by rw [← pow_add]; congr 1; ring
            _ = a ^ ω * a ^ (q * t + k % t) := by rw [ht_eq]
            _ = a ^ (ω + q * t + k % t) := by rw [← pow_add]; congr 1; ring
            _ = a ^ (ω + k % t) := ih
      have hk := (Nat.div_add_mod k t).symm
      calc a ^ (ω + k) = a ^ (ω + (k / t) * t + k % t) := by
            congr 1; rw [Nat.mul_comm]; omega
        _ = a ^ (ω + k % t) := hdiv (k / t)
    have hGgrp : IsGroupSubset G := by
      refine ⟨a ^ ω, ⟨0, ht_pos, by simp⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
        refine ⟨(i + j) % t, Nat.mod_lt _ ht_pos, ?_⟩
        calc a ^ (ω + i) * a ^ (ω + j)
            = a ^ ((ω + ω) + (i + j)) := by rw [← pow_add]; congr 1; omega
          _ = (a ^ ω * a ^ ω) * a ^ (i + j) := by rw [pow_add, pow_add]
          _ = a ^ (ω + (i + j)) := by rw [hω_idem, ← pow_add]
          _ = a ^ (ω + (i + j) % t) := hpow_mod (i + j)
      · rintro _ ⟨i, _, rfl⟩
        constructor
        · rw [← pow_add, show ω + (ω + i) = (ω + ω) + i by omega, pow_add, pow_add, hω_idem,
            ← pow_add]
        · rw [← pow_add, show ω + i + ω = (ω + ω) + i by omega, pow_add, pow_add, hω_idem,
            ← pow_add]
      · rintro _ ⟨i, hi, rfl⟩
        refine ⟨a ^ (ω + (t - i) % t), ⟨(t - i) % t, Nat.mod_lt _ ht_pos, rfl⟩, ?_, ?_⟩
        · have hsum : (ω + i) + (ω + (t - i) % t) = (ω + ω) + (i + (t - i) % t) := by omega
          rw [← pow_add, hsum, pow_add, pow_add, hω_idem, ← pow_add, hpow_mod]
          have hmod0 : (i + (t - i) % t) % t = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (le_of_lt hi),
              Nat.mod_self]
          rw [hmod0, add_zero]
        · have hsum : (ω + (t - i) % t) + (ω + i) = (ω + ω) + ((t - i) % t + i) := by omega
          rw [← pow_add, hsum, pow_add, pow_add, hω_idem, ← pow_add, hpow_mod]
          have hmod0 : ((t - i) % t + i) % t = 0 := by
            rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_sub_of_le (le_of_lt hi), Nat.mod_self]
          rw [hmod0, add_zero]
    let k0 := ω * σ.left.length
    let l0 := ω * σ.right.length
    have hg0_in : a ^ ω ∈ ψ '' contextOfLengths V k0 l0 :=
      ⟨σ ^ ω, ⟨by simp [context_pow_left, listPow_length, k0],
        by simp [context_pow_right, listPow_length, l0]⟩, by simp [a]⟩
    have hg1_in : a ^ (ω + 1) ∈ ψ '' contextOfLengths V k0 l0 := by
      refine ⟨τ * σ ^ (ω - 1), ⟨?_, ?_⟩, ?_⟩
      · simp only [Context.mul_left, List.length_append, hτl, context_pow_left, listPow_length, k0]
        have : 1 + (ω - 1) = ω := by omega
        calc σ.left.length + (ω - 1) * σ.left.length
            = (1 + (ω - 1)) * σ.left.length := by rw [Nat.add_mul, one_mul]
          _ = ω * σ.left.length := by rw [this]
      · simp only [Context.mul_right, List.length_append, hτr, context_pow_right, listPow_length,
        l0]
        have : (ω - 1) + 1 = ω := by omega
        calc (ω - 1) * σ.right.length + σ.right.length
            = ((ω - 1) + 1) * σ.right.length := by rw [Nat.add_mul, one_mul]
          _ = ω * σ.right.length := by rw [this]
      · rw [map_mul, hψ_τ, map_pow]
        change a * a * a ^ (ω - 1) = a ^ (ω + 1)
        rw [mul_assoc, ← pow_succ', show (ω - 1) + 1 = ω by omega, ← pow_succ']
    obtain ⟨c₀, ⟨hc₀l, hc₀r⟩, hψc₀⟩ := hg0_in
    obtain ⟨c₁, ⟨hc₁l, hc₁r⟩, hψc₁⟩ := hg1_in
    have hGsub : G ⊆ ψ '' contextOfLengths V ((t - 1) * k0) ((t - 1) * l0) := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨c₀ ^ (t - 1 - i) * c₁ ^ i, ⟨?_, ?_⟩, ?_⟩
      · simp only [Context.mul_left, List.length_append, context_pow_left, listPow_length,
          hc₀l, hc₁l, ← Nat.add_mul]
        congr 1; omega
      · simp only [Context.mul_right, List.length_append, context_pow_right, listPow_length,
          hc₀r, hc₁r, ← Nat.add_mul]
        congr 1; omega
      · rw [map_mul, map_pow, map_pow, hψc₀, hψc₁, ← pow_mul, ← pow_mul, ← pow_add]
        have hmul_eq : ω * (t - 1 - i) + (ω + 1) * i = ω * (t - 1) + i := by
          have h1 : (ω + 1) * i = ω * i + i := by rw [Nat.add_mul, one_mul]
          have h2 : ω * (t - 1 - i) + ω * i = ω * (t - 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        rw [hmul_eq]
        have hω_pow : ∀ m : ℕ, 0 < m → a ^ (ω * m) = a ^ ω := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => simp
            | succ m =>
              rw [Nat.mul_succ, pow_add, ihm (Nat.succ_pos m), hω_idem]
        rw [pow_add, hω_pow (t - 1) (by omega), ← pow_add]
    have htriv := hqa ((t - 1) * k0) ((t - 1) * l0) G hGsub hGgrp
    have heq01 := htriv ⟨0, ht_pos, rfl⟩ ⟨1, by omega, rfl⟩
    exact hψ_neq ω (by simp only [map_pow]; simpa using heq01)

end Papers.arxiv_2302_13116
