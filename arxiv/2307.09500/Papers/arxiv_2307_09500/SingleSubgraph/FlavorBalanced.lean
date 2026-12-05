module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Papers.arxiv_2307_09500.SingleSubgraph.Connectivity
public import Papers.arxiv_2307_09500.SingleSubgraph.FlavorSinglet

/-!
# Flavor-Balanced Subspace and Perron–Frobenius Ground State on a Single Subgraph

Formalization of the flavor-balanced single-hole subspace `FlavorBalancedSubspace` and the
Perron–Frobenius ground-state analysis of the `U = ∞` `SU(N)` Hubbard Hamiltonian restricted to
`FlavorBalancedSubspace` on an `(N + 1)`-site connected subgraph (Section II,
, Eqs. (3) and (7)–(9), of Kim and Katsura, `arXiv:2307.09500v1`).

## Main declarations

* `IsFlavorBalancedConfig`, `FlavorBalancedSubspace`, `flavorBalancedSubspace_def`,
  `flavorBalancedSubspace_le_singleHoleSubspace`: configurations and subspace in which each of the
  `N` flavors occurs once.
* `signedPermState_mem_flavorBalancedSubspace`, `flavorSingletState_mem_flavorBalancedSubspace`,
  `flavorBalancedSubspace_eq_span_signedPermState`, `flavorBalancedBasis`: orthonormal signed
  permutation basis `{|σ⟩}` spanning `FlavorBalancedSubspace`.
* `hubbardOp_mem_flavorBalancedSubspace`, `flavorBalancedHamiltonianMatrix`,
  `flavorBalancedHamiltonianMatrix_apply`, `hubbardOp_sum_signedPermState`,
  `flavorBalancedHamiltonianMatrix_of_ne`, `flavorBalancedHamiltonianMatrix_transpose`:
  invariance of `FlavorBalancedSubspace` under `hubbardOp` and exact matrix elements `H_FB`
  (Eqs. (7)–(8)).
* `neg_flavorBalancedHamiltonianMatrix_isMetzler`,
  `neg_flavorBalancedHamiltonianMatrix_isBlockIrreducible`, `flavorBalancedGroundEnergy`,
  `existsUnique_flavorBalanced_ground_state`: Metzler and block-irreducibility properties of
  `-H_FB` under `SatisfiesConnectivityCondition`, uniqueness and strict positivity of the
  flavor-balanced ground state (`A σ > 0`), and Rayleigh-quotient energy minimality (Eq. (9)).

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (3) and (7)–(9)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section FlavorBalancedPF

section FlavorBalancedDefs

variable {V : Type*} {N : ℕ}

/-- A configuration `S : Finset (V ×ₗ Fin N)` is **flavor-balanced** if each flavor `a : Fin N`
occurs exactly once in `S`. -/
def IsFlavorBalancedConfig (S : Finset (V ×ₗ Fin N)) : Prop :=
  ∀ a : Fin N, (S.filter (fun p ↦ (ofLex p).2 = a)).card = 1

/-- Definitional expansion of `IsFlavorBalancedConfig`. -/
theorem isFlavorBalancedConfig_def (S : Finset (V ×ₗ Fin N)) :
    IsFlavorBalancedConfig S ↔ ∀ a : Fin N, (S.filter (fun p ↦ (ofLex p).2 = a)).card = 1 :=
  Iff.rfl

/-- Characterization of `IsFlavorBalancedConfig`. -/
@[simp]
theorem isFlavorBalancedConfig_iff {S : Finset (V ×ₗ Fin N)} :
    IsFlavorBalancedConfig S ↔ ∀ a : Fin N, (S.filter (fun p ↦ (ofLex p).2 = a)).card = 1 :=
  Iff.rfl

end FlavorBalancedDefs

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- The **flavor-balanced single-hole subspace** (Section II, Eq. (3)). -/
@[expose] noncomputable def FlavorBalancedSubspace : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ
    {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S ∧ IsFlavorBalancedConfig S)}

/-- Definitional expansion of `FlavorBalancedSubspace`. -/
theorem flavorBalancedSubspace_def :
    FlavorBalancedSubspace (V := V) (N := N) =
      Submodule.span ℝ
        {fockBasis S |
          (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S ∧ IsFlavorBalancedConfig S)} :=
  rfl

/-- `FlavorBalancedSubspace` is contained in `SingleHoleSubspace`. -/
theorem flavorBalancedSubspace_le_singleHoleSubspace :
    FlavorBalancedSubspace (V := V) (N := N) ≤ SingleHoleSubspace (V := V) (N := N) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, hS, rfl⟩
  exact fockBasis_mem_singleHoleSubspace hS.1

private lemma isFlavorBalancedConfig_permSingleHoleState (e : Fin (N + 1) ≃o V)
    (σ : Equiv.Perm (Fin (N + 1))) :
    IsFlavorBalancedConfig (permSingleHoleState e id σ).toModeSet := by
  intro a; rw [Finset.card_eq_one]
  refine ⟨modeIdx (e (σ.symm (Fin.succ a))) a, ?_⟩
  ext p
  simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, permSingleHoleState_occ,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hocc, rfl⟩
    rcases Fin.eq_zero_or_eq_succ (σ (e.symm (ofLex p).1)) with h | ⟨m, h⟩
    · rw [h] at hocc; simp at hocc
    · rw [h] at hocc; simp only [Fin.cases_succ, id_eq, Option.some.injEq] at hocc
      have heq1 : e.symm (ofLex p).1 = σ.symm (Fin.succ (ofLex p).2) :=
        ((Equiv.symm_apply_eq σ).mpr (hocc ▸ h).symm).symm
      have hfst : (ofLex p).1 = e (σ.symm (Fin.succ (ofLex p).2)) := by simpa using congr_arg e heq1
      exact ofLex_inj.mp (Prod.ext hfst rfl)
  · rintro rfl; refine ⟨?_, rfl⟩
    change Fin.cases none (fun m ↦ some m) (σ (e.symm (e (σ.symm (Fin.succ a))))) = some a
    simp

private lemma existsUnique_perm_of_isSingleHole_flavorBalanced
    (e : Fin (N + 1) ≃o V)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S ∧ IsFlavorBalancedConfig S) :
    ∃ σ : Equiv.Perm (Fin (N + 1)), (permSingleHoleState e id σ).toModeSet = S := by
  classical
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS.1
  have hex : ∀ a : Fin N, ∃! k : Fin (N + 1), c.occ (e k) = some a := fun a ↦ by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hS.2 a)
    obtain ⟨hp_set, hp_snd⟩ := Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)
    have hp_occ : c.occ (ofLex p).1 = some a :=
      hp_snd ▸ (SingleHoleState.mem_toModeSet c p).mp hp_set
    refine ⟨e.symm (ofLex p).1, by simpa using hp_occ, fun k hk ↦ ?_⟩
    have hk_mem : modeIdx (e k) a ∈ c.toModeSet.filter (fun q ↦ (ofLex q).2 = a) :=
      Finset.mem_filter.mpr ⟨(SingleHoleState.mem_toModeSet c _).mpr hk, rfl⟩
    rw [hp, Finset.mem_singleton] at hk_mem
    have hfst : (ofLex (modeIdx (e k) a)).1 = (ofLex p).1 :=
      congr_arg (fun q ↦ (ofLex q).1) hk_mem
    change e k = (ofLex p).1 at hfst
    exact (e.symm_apply_eq.mpr hfst.symm).symm
  let chooseIdx : Fin N → Fin (N + 1) := fun a ↦ Classical.choose (hex a)
  have hchooseIdx : ∀ a, c.occ (e (chooseIdx a)) = some a :=
    fun a ↦ (Classical.choose_spec (hex a)).1
  let invF : Fin (N + 1) → Fin (N + 1) := Fin.cases (e.symm c.hole) chooseIdx
  have hinvF_inj : Function.Injective invF := by
    intro x y hxy
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ a =>
        exfalso; have h1 := hchooseIdx a; have heq := congr_arg e hxy
        dsimp only [invF, Fin.cases_zero, Fin.cases_succ] at heq
        rw [e.apply_symm_apply] at heq; rw [← heq, c.occ_hole] at h1; cases h1
    | succ a =>
      cases y using Fin.cases with
      | zero =>
        exfalso; have h1 := hchooseIdx a; have heq := congr_arg e hxy
        dsimp only [invF, Fin.cases_zero, Fin.cases_succ] at heq
        rw [e.apply_symm_apply] at heq; rw [heq, c.occ_hole] at h1; cases h1
      | succ b =>
        dsimp only [invF, Fin.cases_succ] at hxy
        have ha := hchooseIdx a; have hb := hchooseIdx b; rw [hxy, hb] at ha
        exact congr_arg Fin.succ (Option.some.inj ha.symm)
  let σinv : Equiv.Perm (Fin (N + 1)) :=
    Equiv.ofBijective invF ((Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinvF_inj, rfl⟩)
  let σ : Equiv.Perm (Fin (N + 1)) := σinv.symm
  refine ⟨σ, congr_arg SingleHoleState.toModeSet (SingleHoleState.ext (funext fun v ↦ ?_))⟩
  rw [permSingleHoleState_occ]
  have h0 : σ (e.symm c.hole) = 0 := (Equiv.symm_apply_eq σinv).mpr (by simp [σinv, invF])
  have ha : ∀ a : Fin N, σ (chooseIdx a) = Fin.succ a := fun a ↦
    (Equiv.symm_apply_eq σinv).mpr (by simp [σinv, invF])
  by_cases hvh : v = c.hole
  · subst hvh; simp [h0]
  · obtain ⟨a, ha_occ⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hvh)
    have hch : chooseIdx a = e.symm v :=
      ((Classical.choose_spec (hex a)).2 (e.symm v) (by simpa using ha_occ)).symm
    rw [← hch, ha a, Fin.cases_succ, id_eq, ← ha_occ]

/-- Every signed permutation state `signedPermState e id σ` lies in `FlavorBalancedSubspace`. -/
theorem signedPermState_mem_flavorBalancedSubspace (e : Fin (N + 1) ≃o V)
    (σ : Equiv.Perm (Fin (N + 1))) :
    signedPermState e id σ ∈ FlavorBalancedSubspace (V := V) (N := N) := by
  rw [signedPermState_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
    ⟨(permSingleHoleState e id σ).isSingleHoleConfig_toModeSet,
      isFlavorBalancedConfig_permSingleHoleState e σ⟩, rfl⟩)

/-- Every flavor-singlet state `flavorSingletState e i` lies in `FlavorBalancedSubspace`. -/
theorem flavorSingletState_mem_flavorBalancedSubspace (e : Fin (N + 1) ≃o V) (i : Fin (N + 1)) :
    flavorSingletState e i ∈ FlavorBalancedSubspace (V := V) (N := N) := by
  rw [flavorSingletState_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  split_ifs
  · exact signedPermState_mem_flavorBalancedSubspace e σ
  · exact Submodule.zero_mem _

/-- `FlavorBalancedSubspace` equals the span of `signedPermState e id σ`. -/
theorem flavorBalancedSubspace_eq_span_signedPermState (e : Fin (N + 1) ≃o V) :
    FlavorBalancedSubspace (V := V) (N := N) =
      Submodule.span ℝ (Set.range (fun σ : Equiv.Perm (Fin (N + 1)) ↦ signedPermState e id σ)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨σ, hσ⟩ := existsUnique_perm_of_isSingleHole_flavorBalanced e hS
    have hvec : fockBasis S = permSignFactor σ • signedPermState e id σ := by
      rw [signedPermState_def, hσ, smul_smul, permSignFactor_sq σ, one_smul]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  · rintro _ ⟨σ, rfl⟩; exact signedPermState_mem_flavorBalancedSubspace e σ

/-- Orthonormal basis `{|σ⟩}` of `FlavorBalancedSubspace` indexed by `Equiv.Perm (Fin (N + 1))`. -/
noncomputable def flavorBalancedBasis (e : Fin (N + 1) ≃o V) :
    Module.Basis (Equiv.Perm (Fin (N + 1))) ℝ (FlavorBalancedSubspace (V := V) (N := N)) :=
  Module.Basis.mk
    (v := fun σ ↦ ⟨signedPermState e id σ, signedPermState_mem_flavorBalancedSubspace e σ⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg σ
      have hval : ∑ τ : Equiv.Perm (Fin (N + 1)), g τ • signedPermState e id τ = 0 := by
        simpa using congr_arg Subtype.val hg
      exact Fintype.linearIndependent_iff.mp (linearIndependent_signedPermState e) g hval σ)
    (by
      rintro ⟨ψ, hψ⟩ _
      rw [flavorBalancedSubspace_eq_span_signedPermState e,
        Submodule.mem_span_range_iff_exists_fun] at hψ
      obtain ⟨c, hc⟩ := hψ
      have hvec : (⟨ψ, ‹_›⟩ : FlavorBalancedSubspace (V := V) (N := N)) =
          ∑ σ : Equiv.Perm (Fin (N + 1)), c σ •
            ⟨signedPermState e id σ, signedPermState_mem_flavorBalancedSubspace e σ⟩ := by
        apply Subtype.ext; simpa using hc.symm
      rw [hvec]
      exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩))

private lemma eq_sum_fockInner_signedPermState (e : Fin (N + 1) ≃o V) {ψ : FockSpace V N}
    (hψ : ψ ∈ FlavorBalancedSubspace (V := V) (N := N)) :
    ψ = ∑ σ : Equiv.Perm (Fin (N + 1)),
      fockInner (signedPermState e id σ) ψ • signedPermState e id σ := by
  rw [flavorBalancedSubspace_eq_span_signedPermState e,
    Submodule.mem_span_range_iff_exists_fun] at hψ
  obtain ⟨c, rfl⟩ := hψ
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1; rw [fockInner_sum_right]
  have hterm : ∀ τ : Equiv.Perm (Fin (N + 1)),
      fockInner (signedPermState e id σ) (c τ • signedPermState e id τ) =
        if τ = σ then c σ else 0 := fun τ ↦ by
    rw [fockInner_smul_right, signedPermState_inner e σ τ]
    by_cases h : τ = σ
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl (fun τ _ ↦ hterm τ), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ σ)]

private lemma projHoppingOp_symm (t : V → V → ℝ) (ht : ∀ u v, t u v = t v u) (u w : V) :
    projHoppingOp (N := N) t u w = projHoppingOp t w u := by
  have hhop : hoppingOp (N := N) t u w = hoppingOp t w u := by
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [hoppingOp_apply, ht u w, add_comm]
  rw [projHoppingOp_def, projHoppingOp_def, hhop]

private lemma totalHoppingOp_signedPermState (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) (τ : Equiv.Perm (Fin (N + 1))) :
    totalHoppingOp G params.t (signedPermState e id τ) =
      ∑ i : Fin (N + 1),
        @ite _ (G.Adj (e i) (e (τ.symm 0))) (Classical.propDecidable _)
          ((-params.t (e i) (e (τ.symm 0))) • signedPermState e id (τ * Equiv.swap i (τ.symm 0)))
          0 := by
  classical
  set j : Fin (N + 1) := τ.symm 0
  have hj : τ j = 0 := τ.apply_symm_apply 0
  set c := permSingleHoleState e id τ
  have hhole_c : c.hole = e j := by rw [permSingleHoleState_hole]
  have hhop_term : ∀ u w : V, G.Adj u w →
      projHoppingOp params.t u w (signedPermState e id τ) =
        if u = e j then
          (-params.t w (e j)) • signedPermState e id (τ * Equiv.swap (e.symm w) j)
        else if w = e j then
          (-params.t u (e j)) • signedPermState e id (τ * Equiv.swap (e.symm u) j)
        else 0 := fun u w hadj ↦ by
    have huw : u ≠ w := G.ne_of_adj hadj
    by_cases huj : u = e j
    · subst huj; rw [ite_eq_left rfl, projHoppingOp_symm params.t params.t_symm (e j) w]
      have hne : e.symm w ≠ j := fun h ↦ huw (e.symm.injective (by simpa using h)).symm
      have h := projHoppingOp_signedPermState_of_hole params.t e id τ hne hj
      rwa [e.apply_symm_apply] at h
    · rw [ite_eq_right huj]
      by_cases hwj : w = e j
      · subst hwj; rw [ite_eq_left rfl]
        have hne : e.symm u ≠ j := fun h ↦ huw (e.symm.injective (by simpa using h))
        have h := projHoppingOp_signedPermState_of_hole params.t e id τ hne hj
        rwa [e.apply_symm_apply] at h
      · have hnot1 : c.hole ≠ u := fun h ↦ huj (h.symm.trans hhole_c)
        have hnot2 : c.hole ≠ w := fun h ↦ hwj (h.symm.trans hhole_c)
        rw [ite_eq_right hwj, signedPermState_def, map_smul,
          projHoppingOp_fockBasis_singleHole params.t huw c,
          dite_eq_right hnot1, dite_eq_right hnot2, smul_zero]
  rw [totalHoppingOp_def, LinearMap.smul_apply]
  simp only [LinearMap.sum_apply,
    apply_ite (fun f : Module.End ℝ (FockSpace V N) ↦ f (signedPermState e id τ)),
    LinearMap.zero_apply]
  have hsplit : (∑ u : V, ∑ w : V,
      @ite _ (G.Adj u w) (Classical.propDecidable _)
        (projHoppingOp params.t u w (signedPermState e id τ)) 0) =
      ∑ u : V, ∑ w : V,
        ((if u = e j ∧ G.Adj w (e j) then
            (-params.t w (e j)) • signedPermState e id (τ * Equiv.swap (e.symm w) j)
          else 0) +
         (if w = e j ∧ G.Adj u (e j) then
            (-params.t u (e j)) • signedPermState e id (τ * Equiv.swap (e.symm u) j)
          else 0)) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : G.Adj u w
    · rw [ite_eq_left hadj, hhop_term u w hadj]
      by_cases huj : u = e j
      · subst huj; simp [hadj.symm, (G.ne_of_adj hadj).symm]
      · by_cases hwj : w = e j
        · subst hwj; simp [hadj, huj]
        · simp [huj, hwj]
    · rw [ite_eq_right hadj]
      by_cases huj : u = e j
      · subst huj; simp [show ¬ G.Adj w (e j) from fun h ↦ hadj h.symm]
      · by_cases hwj : w = e j
        · subst hwj; simp [huj, hadj]
        · simp [huj, hwj]
  rw [hsplit]; simp_rw [Finset.sum_add_distrib]
  have hcomm1 : (∑ u : V, ∑ w : V,
      if u = e j ∧ G.Adj w (e j) then
        (-params.t w (e j)) • signedPermState e id (τ * Equiv.swap (e.symm w) j)
      else 0) =
      ∑ i : Fin (N + 1), if G.Adj (e i) (e j) then
        (-params.t (e i) (e j)) • signedPermState e id (τ * Equiv.swap i j)
      else 0 := by
    rw [Finset.sum_comm]
    simp_rw [fun w : V ↦ show (∑ u : V, if u = e j ∧ G.Adj w (e j) then
        (-params.t w (e j)) • signedPermState e id (τ * Equiv.swap (e.symm w) j) else 0) =
        if G.Adj w (e j) then
          (-params.t w (e j)) • signedPermState e id (τ * Equiv.swap (e.symm w) j)
        else 0 by by_cases hw : G.Adj w (e j) <;> simp [hw]]
    exact Fintype.sum_equiv e.symm _ _ fun w ↦ by simp
  have hcomm2 : (∑ u : V, ∑ w : V,
      if w = e j ∧ G.Adj u (e j) then
        (-params.t u (e j)) • signedPermState e id (τ * Equiv.swap (e.symm u) j)
      else 0) =
      ∑ i : Fin (N + 1), if G.Adj (e i) (e j) then
        (-params.t (e i) (e j)) • signedPermState e id (τ * Equiv.swap i j)
      else 0 := by
    simp_rw [fun u : V ↦ show (∑ w : V, if w = e j ∧ G.Adj u (e j) then
        (-params.t u (e j)) • signedPermState e id (τ * Equiv.swap (e.symm u) j) else 0) =
        if G.Adj u (e j) then
          (-params.t u (e j)) • signedPermState e id (τ * Equiv.swap (e.symm u) j)
        else 0 by by_cases hu : G.Adj u (e j) <;> simp [hu]]
    exact Fintype.sum_equiv e.symm _ _ fun u ↦ by simp
  rw [hcomm1, hcomm2, ← two_smul ℝ, smul_smul]; norm_num

private lemma hubbardOp_signedPermState (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) (τ : Equiv.Perm (Fin (N + 1))) :
    hubbardOp G params (signedPermState e id τ) =
      (∑ i : Fin (N + 1),
        @ite _ (G.Adj (e i) (e (τ.symm 0))) (Classical.propDecidable _)
          ((-params.t (e i) (e (τ.symm 0))) • signedPermState e id (τ * Equiv.swap i (τ.symm 0)))
          0) +
      params.Vpot (occProfile (permSingleHoleState e id τ).toModeSet) •
        signedPermState e id τ := by
  classical
  have hsingle : IsSingleOccupancy (permSingleHoleState e id τ).toModeSet :=
    (permSingleHoleState e id τ).isSingleHoleConfig_toModeSet.1
  rw [hubbardOp_def, LinearMap.add_apply, totalHoppingOp_signedPermState G params e τ]
  congr 1; dsimp only [LinearMap.comp_apply]
  rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle,
    map_smul, densityInteractionOp_fockBasis, smul_smul, map_smul,
    gutzwillerProj_fockBasis, ite_eq_left hsingle, smul_smul, mul_comm, ← smul_smul]

/-- `hubbardOp G params` leaves `FlavorBalancedSubspace` invariant. -/
theorem hubbardOp_mem_flavorBalancedSubspace (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V)
    {ψ : FockSpace V N} (hψ : ψ ∈ FlavorBalancedSubspace (V := V) (N := N)) :
    hubbardOp G params ψ ∈ FlavorBalancedSubspace (V := V) (N := N) := by
  rw [flavorBalancedSubspace_eq_span_signedPermState e] at hψ ⊢
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨τ, rfl⟩
  rw [hubbardOp_signedPermState]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩))
  by_cases hadj : G.Adj (e i) (e (τ.symm 0))
  · rw [ite_eq_left hadj]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [ite_eq_right hadj]; exact Submodule.zero_mem _

/-- The Hamiltonian matrix `H_FB` of `hubbardOp G params` in the orthonormal signed permutation
basis `{|σ⟩}` of `FlavorBalancedSubspace` (Eqs. (7)–(8)). -/
@[expose] noncomputable def flavorBalancedHamiltonianMatrix (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V) :
    Matrix (Equiv.Perm (Fin (N + 1))) (Equiv.Perm (Fin (N + 1))) ℝ :=
  Matrix.of fun σ τ ↦
    fockInner (signedPermState e id σ) (hubbardOp G params (signedPermState e id τ))

/-- Evaluation of `flavorBalancedHamiltonianMatrix`. -/
theorem flavorBalancedHamiltonianMatrix_apply (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) (σ τ : Equiv.Perm (Fin (N + 1))) :
    flavorBalancedHamiltonianMatrix G params e σ τ =
      fockInner (signedPermState e id σ) (hubbardOp G params (signedPermState e id τ)) := rfl

/-- Coordinate expansion of `hubbardOp G params (∑ τ, w τ • |τ⟩)` in the `{|σ⟩}` basis. -/
theorem hubbardOp_sum_signedPermState (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) (w : Equiv.Perm (Fin (N + 1)) → ℝ) :
    hubbardOp G params (∑ τ : Equiv.Perm (Fin (N + 1)), w τ • signedPermState e id τ) =
      ∑ σ : Equiv.Perm (Fin (N + 1)),
        (flavorBalancedHamiltonianMatrix G params e *ᵥ w) σ • signedPermState e id σ := by
  have hsingle : ∀ τ : Equiv.Perm (Fin (N + 1)),
      hubbardOp G params (signedPermState e id τ) =
        ∑ σ : Equiv.Perm (Fin (N + 1)),
          flavorBalancedHamiltonianMatrix G params e σ τ • signedPermState e id σ := fun τ ↦
    eq_sum_fockInner_signedPermState e
      (hubbardOp_mem_flavorBalancedSubspace G params e
        (signedPermState_mem_flavorBalancedSubspace e τ))
  rw [map_sum]; simp_rw [map_smul, hsingle, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _

/-- Off-diagonal entries of `flavorBalancedHamiltonianMatrix G params e` (Eqs. (7)–(8)). -/
theorem flavorBalancedHamiltonianMatrix_of_ne (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) {σ τ : Equiv.Perm (Fin (N + 1))} (hne : σ ≠ τ) :
    flavorBalancedHamiltonianMatrix G params e σ τ =
      @ite _ (∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧
          τ j = 0 ∧ σ = τ * Equiv.swap i j) (Classical.propDecidable _)
        (-params.t (e (σ.symm 0)) (e (τ.symm 0))) 0 := by
  classical
  rw [flavorBalancedHamiltonianMatrix_apply, hubbardOp_signedPermState, fockInner_add_right,
    fockInner_smul_right, signedPermState_inner e σ τ, ite_eq_right hne, mul_zero, add_zero,
    fockInner_sum_right]
  have hj_eq : τ (τ.symm 0) = 0 := τ.apply_symm_apply 0
  have hterm : ∀ i : Fin (N + 1),
      fockInner (signedPermState e id σ)
        (@ite _ (G.Adj (e i) (e (τ.symm 0))) (Classical.propDecidable _)
          ((-params.t (e i) (e (τ.symm 0))) •
            signedPermState e id (τ * Equiv.swap i (τ.symm 0))) 0) =
        if G.Adj (e i) (e (τ.symm 0)) ∧ σ = τ * Equiv.swap i (τ.symm 0) then
          -params.t (e (σ.symm 0)) (e (τ.symm 0))
        else 0 := fun i ↦ by
    by_cases hadj : G.Adj (e i) (e (τ.symm 0))
    · rw [ite_eq_left hadj, fockInner_smul_right,
        signedPermState_inner e σ (τ * Equiv.swap i (τ.symm 0))]
      by_cases hσeq : σ = τ * Equiv.swap i (τ.symm 0)
      · have hsymm : σ.symm 0 = i := by rw [hσeq, Equiv.symm_apply_eq]; simp
        rw [ite_eq_left hσeq, ite_eq_left ⟨hadj, hσeq⟩, hsymm, mul_one]
      · rw [ite_eq_right hσeq, ite_eq_right (fun h ↦ hσeq h.2), mul_zero]
    · rw [ite_eq_right hadj, ite_eq_right (fun h ↦ hadj h.1), fockInner_zero_right]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  by_cases hex : ∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧
      τ j = 0 ∧ σ = τ * Equiv.swap i j
  · obtain ⟨i₀, j₀, hij, hadj₀, hj₀, hσeq⟩ := hex
    have hj_uniq : j₀ = τ.symm 0 := (τ.symm_apply_eq.mpr hj₀.symm).symm
    subst hj_uniq
    rw [ite_eq_left ⟨i₀, τ.symm 0, hij, hadj₀, hj₀, hσeq⟩, Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hadj₀, hσeq⟩]
    · intro i _ hi_ne; refine ite_eq_right ?_; rintro ⟨_, hσi⟩
      have hsw : Equiv.swap i (τ.symm 0) = Equiv.swap i₀ (τ.symm 0) :=
        mul_left_cancel (hσi.symm.trans hσeq)
      have happ := Equiv.congr_fun hsw (τ.symm 0)
      simp only [Equiv.swap_apply_right] at happ; exact hi_ne happ
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
    rintro ⟨hadj_i, hσi⟩
    exact hex ⟨i, τ.symm 0, fun heq ↦ G.loopless.irrefl _ (heq ▸ hadj_i), hadj_i, hj_eq, hσi⟩

/-- Symmetry of `flavorBalancedHamiltonianMatrix G params e`: `H_FBᵀ = H_FB`. -/
theorem flavorBalancedHamiltonianMatrix_transpose (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) :
    (flavorBalancedHamiltonianMatrix G params e)ᵀ = flavorBalancedHamiltonianMatrix G params e := by
  ext σ τ; rw [Matrix.transpose_apply]
  by_cases hστ : σ = τ
  · subst hστ; rfl
  · rw [flavorBalancedHamiltonianMatrix_of_ne G params e hστ,
      flavorBalancedHamiltonianMatrix_of_ne G params e (Ne.symm hστ)]
    have hiff : (∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧
        σ j = 0 ∧ τ = σ * Equiv.swap i j) ↔
        (∃ i' j' : Fin (N + 1), i' ≠ j' ∧ G.Adj (e i') (e j') ∧
        τ j' = 0 ∧ σ = τ * Equiv.swap i' j') :=
      ⟨fun ⟨i, j, hij, hadj, hj, hτ⟩ ↦ ⟨j, i, hij.symm, hadj.symm, by simp [hτ, hj],
          by rw [hτ, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]⟩,
        fun ⟨i', j', hij', hadj', hj', hσ⟩ ↦ ⟨j', i', hij'.symm, hadj'.symm, by simp [hσ, hj'],
          by rw [hσ, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]⟩⟩
    by_cases hex : ∃ i j : Fin (N + 1), i ≠ j ∧ G.Adj (e i) (e j) ∧
        σ j = 0 ∧ τ = σ * Equiv.swap i j
    · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex), params.t_symm]
    · rw [ite_eq_right hex, ite_eq_right (fun h ↦ hex (hiff.mpr h))]

/-- Negated Hamiltonian `-H_FB` is Metzler (Eq. (8)). -/
theorem neg_flavorBalancedHamiltonianMatrix_isMetzler (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V) :
    (-flavorBalancedHamiltonianMatrix G params e).IsMetzler := by
  intro σ τ hne
  rw [Matrix.neg_apply, flavorBalancedHamiltonianMatrix_of_ne G params e hne]
  split_ifs with hex
  · obtain ⟨i, j, _, hadj, hj, rfl⟩ := hex
    have hσ0 : (τ * Equiv.swap i j).symm 0 = i := (Equiv.symm_apply_eq _).mpr (by simp [hj])
    have hτ0 : τ.symm 0 = j := (Equiv.symm_apply_eq _).mpr hj.symm
    rw [neg_neg, hσ0, hτ0]; exact (params.t_pos hadj).le
  · simp

/-- Under `SatisfiesConnectivityCondition G e`, `-H_FB` is block-irreducible (Eq. (8)). -/
theorem neg_flavorBalancedHamiltonianMatrix_isBlockIrreducible (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V)
    (hconn : SatisfiesConnectivityCondition G e) :
    (-flavorBalancedHamiltonianMatrix G params e).IsBlockIrreducible := by
  refine ⟨⟨1⟩, ?_⟩
  rintro ⟨s, ⟨τ₀, hτ₀⟩, hsne, hzero⟩
  have hin_s : ∀ σ : Equiv.Perm (Fin (N + 1)),
      Relation.ReflTransGen (HopStep G e) σ τ₀ → σ ∈ s := by
    intro σ hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact hτ₀
    | @head α β hstep _ ih =>
      by_contra hα
      rw [hopStep_def] at hstep
      obtain ⟨i, j, hij, hadj, hj, rfl⟩ := hstep
      have hne : (α * Equiv.swap i j) ≠ α := fun h ↦ by
        have hsw : Equiv.swap i j = 1 := mul_left_cancel (h.trans (mul_one α).symm)
        have happ := Equiv.congr_fun hsw i
        simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at happ; exact hij happ.symm
      have hhex : ∃ i' j' : Fin (N + 1), i' ≠ j' ∧ G.Adj (e i') (e j') ∧
          (α * Equiv.swap i j) j' = 0 ∧ α = α * Equiv.swap i j * Equiv.swap i' j' :=
        ⟨j, i, hij.symm, hadj.symm, by simp [hj],
          by rw [Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      have hpos : 0 < (-flavorBalancedHamiltonianMatrix G params e) α (α * Equiv.swap i j) := by
        rw [Matrix.neg_apply, flavorBalancedHamiltonianMatrix_of_ne G params e hne.symm,
          ite_eq_left hhex, neg_neg]
        have h1 : (α * Equiv.swap i j).symm 0 = i := (Equiv.symm_apply_eq _).mpr (by simp [hj])
        have h2 : α.symm 0 = j := (Equiv.symm_apply_eq _).mpr hj.symm
        rw [h1, h2]; exact params.t_pos hadj.symm
      exact hpos.ne' (hzero α hα (α * Equiv.swap i j) ih)
  have hex_not : ∃ σ₀ : Equiv.Perm (Fin (N + 1)), σ₀ ∉ s := by
    by_contra hall; push Not at hall; exact hsne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨σ₀, hσ₀⟩ := hex_not
  exact hσ₀ (hin_s σ₀ ((satisfiesConnectivityCondition_def G e).mp hconn σ₀ τ₀))

/-- Ground-state energy `E₀ = -spectralBound (-H_FB)` on `FlavorBalancedSubspace`. -/
@[expose] noncomputable def flavorBalancedGroundEnergy (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V) : ℝ :=
  -Matrix.spectralBound (-flavorBalancedHamiltonianMatrix G params e)

/-- Definitional expansion of `flavorBalancedGroundEnergy`. -/
theorem flavorBalancedGroundEnergy_def (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V) :
    flavorBalancedGroundEnergy G params e =
      -Matrix.spectralBound (-flavorBalancedHamiltonianMatrix G params e) := rfl

/-- **Perron–Frobenius Ground State on `FlavorBalancedSubspace` (Eq. (9))**. -/
theorem existsUnique_flavorBalanced_ground_state (G : SimpleGraph V) (params : HubbardParams G)
    (e : Fin (N + 1) ≃o V) (hconn : SatisfiesConnectivityCondition G e) :
    ∃ A : Equiv.Perm (Fin (N + 1)) → ℝ,
      (∀ σ, 0 < A σ) ∧
      flavorBalancedHamiltonianMatrix G params e *ᵥ A =
        flavorBalancedGroundEnergy G params e • A ∧
      (∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
        flavorBalancedGroundEnergy G params e * (dotProduct w w) ≤
          dotProduct w (flavorBalancedHamiltonianMatrix G params e *ᵥ w)) ∧
      (∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
        flavorBalancedHamiltonianMatrix G params e *ᵥ w =
          flavorBalancedGroundEnergy G params e • w →
        ∃ c : ℝ, w = c • A) := by
  set H := flavorBalancedHamiltonianMatrix G params e
  set M := -H
  have hM_metzler : M.IsMetzler := neg_flavorBalancedHamiltonianMatrix_isMetzler G params e
  have hM_irr : M.IsBlockIrreducible :=
    neg_flavorBalancedHamiltonianMatrix_isBlockIrreducible G params e hconn
  obtain ⟨_, _, A, hA_pos, hMA, _⟩ :=
    hM_metzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hM_irr
  have hHA : H *ᵥ A = flavorBalancedGroundEnergy G params e • A := by
    have hneg : -(H *ᵥ A) = Matrix.spectralBound M • A := by simpa [M, Matrix.neg_mulVec] using hMA
    ext σ; have h1 := congrFun hneg σ
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, flavorBalancedGroundEnergy_def] at h1 ⊢
    linarith
  have huniq : ∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
      H *ᵥ w = flavorBalancedGroundEnergy G params e • w → ∃ c : ℝ, w = c • A := fun w hw ↦ by
    have hMw : M *ᵥ w = Matrix.spectralBound M • w := by
      ext σ; have h1 := congrFun hw σ
      simp only [M, Matrix.neg_mulVec, Pi.neg_apply, flavorBalancedGroundEnergy_def,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    exact hM_metzler.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible
      hM_irr hA_pos hMA hMw
  have hsymm : Hᵀ = H := flavorBalancedHamiltonianMatrix_transpose G params e
  have hM_symm : ∀ σ τ, M τ σ = M σ τ := fun σ τ ↦ by
    have h1 : Hᵀ τ σ = H τ σ := congrFun (congrFun hsymm τ) σ
    simp only [Matrix.transpose_apply] at h1; simp [M, h1]
  have hrayleigh : ∀ w : Equiv.Perm (Fin (N + 1)) → ℝ,
      flavorBalancedGroundEnergy G params e * (dotProduct w w) ≤ dotProduct w (H *ᵥ w) := fun w ↦ by
    let u : Equiv.Perm (Fin (N + 1)) → ℝ := fun σ ↦ w σ / A σ
    have hw_eq : ∀ σ, w σ = u σ * A σ := fun σ ↦ (div_mul_cancel₀ (w σ) (hA_pos σ).ne').symm
    have hs_diag : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        (M σ τ * A τ) * (u σ ^ 2 * A σ)) =
        (-flavorBalancedGroundEnergy G params e) * dotProduct w w := by
      have hrow : ∀ σ : Equiv.Perm (Fin (N + 1)),
          (∑ τ : Equiv.Perm (Fin (N + 1)), (M σ τ * A τ) * (u σ ^ 2 * A σ)) =
            (-flavorBalancedGroundEnergy G params e) * (w σ * w σ) := fun σ ↦ by
        rw [← Finset.sum_mul]
        have hMσ : ∑ τ, M σ τ * A τ = (-flavorBalancedGroundEnergy G params e) * A σ := by
          simpa [M, Matrix.mulVec, dotProduct, flavorBalancedGroundEnergy_def] using
            congrFun hMA σ
        rw [hMσ]; have h1 : (u σ * A σ) ^ 2 = w σ ^ 2 := by rw [← hw_eq σ]
        calc
          -flavorBalancedGroundEnergy G params e * A σ * (u σ ^ 2 * A σ)
              = -flavorBalancedGroundEnergy G params e * (u σ * A σ) ^ 2 := by ring
          _ = -flavorBalancedGroundEnergy G params e * (w σ * w σ) := by rw [h1]; ring
      simp_rw [hrow, ← Finset.mul_sum, dotProduct]
    have hquad : ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        M σ τ * A σ * A τ * (u σ - u τ) ^ 2 =
        2 * (dotProduct w (H *ᵥ w) - flavorBalancedGroundEnergy G params e * dotProduct w w) := by
      have hexp : ∀ σ τ : Equiv.Perm (Fin (N + 1)),
          M σ τ * A σ * A τ * (u σ - u τ) ^ 2 =
            (M σ τ * A τ) * (u σ ^ 2 * A σ) + (M τ σ * A σ) * (u τ ^ 2 * A τ) -
              2 * (w σ * M σ τ * w τ) := fun σ τ ↦ by
        rw [hM_symm, ← (hw_eq σ).symm, ← (hw_eq τ).symm]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs2 : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
          (M τ σ * A σ) * (u τ ^ 2 * A τ)) =
          (-flavorBalancedGroundEnergy G params e) * dotProduct w w := by
        rw [Finset.sum_comm]; exact hs_diag
      have hs3 : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
          2 * (w σ * M σ τ * w τ)) = - (2 * dotProduct w (H *ᵥ w)) := by
        have hrow : ∀ σ : Equiv.Perm (Fin (N + 1)),
            (∑ τ : Equiv.Perm (Fin (N + 1)), 2 * (w σ * M σ τ * w τ)) =
              - (2 * (w σ * (H *ᵥ w) σ)) := fun σ ↦ by
          simp only [M, Matrix.neg_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
        simp_rw [hrow, Finset.sum_neg_distrib, ← Finset.mul_sum, dotProduct]
      rw [hs_diag, hs2, hs3]; ring
    have hnonneg : 0 ≤ ∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        M σ τ * A σ * A τ * (u σ - u τ) ^ 2 := by
      refine Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ ?_
      by_cases hστ : σ = τ
      · subst hστ; simp [sub_self]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hM_metzler σ τ hστ) (hA_pos σ).le)
          (hA_pos τ).le) (sq_nonneg _)
    linarith
  exact ⟨A, hA_pos, hHA, hrayleigh, huniq⟩

end FlavorBalancedPF

end Papers.arxiv_2307_09500
