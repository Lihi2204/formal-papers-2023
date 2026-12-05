module

public import Papers.arxiv_2311_09666.Classification
public import Papers.arxiv_2311_09666.DipoleAndTriangle
public import Papers.arxiv_2311_09666.OrderFourSymmetries

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Symmetries, Duality, Wilson Orbits, and Cayley Maps (Section 7)

This module formalizes all results in Section 7 of Gyürki–Pavlíková–Širáň (`arXiv:2311.09666`),
proved entirely under standard Lean axioms:

- **Chirality and reflexibility (Proposition 4)**:
  `isReflexible_of_le_four`, `chiral_of_five_le`, `prop_refl`, and `prop_refl_cases` show that an
  orientably-regular embedding of $K_r^{(t)}$ ($r \ge 2$, $t \ge 1$) is reflexible if and only if
  $r \le 4$ (and chiral for all $r \ge 5$).
- **Self-duality (Proposition 5)**: `isSelfDual_of_four_lt_iff` and
  `prop_dual` completely characterize self-dual orientably-regular embeddings of $K_r^{(t)}$ across
  $r = 2$, $r = 3$, $r = 4$, and $r > 4$ (where self-duality holds iff $r \in \{5, 9\}$ and $t$ is
  odd).
- **Rotational powers / Wilson orbits (Proposition 6)**:
  `wilsonOrbit_card_three`, `wilsonOrbit_card_of_four_lt_odd`, `wilsonOrbit_card_of_four_lt_even`,
  `wilsonOrbitRel_two_iff`, `wilsonOrbit_card_two`, and `prop_Wil` count the exact number of
  Wilson orbits on orientably-regular embeddings of $K_q^{(t)}$.
- **Cayley maps, balanced Cayley maps, Erratum 3, and $K_4^{(4)}$ witness**:
  `isRegularVertexSubgroup_commutator_of_four_lt`, `isBalancedCayleyMap_of_four_lt`,
  `isBalancedCayleyMap_of_ne_two_four`, the $q = 2$ non-balanced counterexample
  `erratum_balanced_cayley_q_eq_two` ($K_2^{(3)}$ with $f = 2 \in \mathbb{Z}/3\mathbb{Z}$), and
  the full $K_4^{(4)}$ witness `witness_K4_4`.
-/

public section

namespace Papers.arxiv_2311_09666

universe u

open PaperLib Polynomial TauCeti
open scoped PaperLib.RibbonGraph

/-! ### Shared Local Helpers -/

section Helpers

private lemma one_le_k_of_four_lt_sym {p k : ℕ} (hq : 4 < p ^ k) : 1 ≤ k := by
  by_contra h
  have hk0 : k = 0 := by omega
  rw [hk0, pow_zero] at hq
  omega

private lemma exists_isMonicPrimitivePoly_sym (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ μ : Polynomial (ZMod p), IsMonicPrimitivePoly p k μ := by
  obtain ⟨ξ, hξgen⟩ := IsCyclic.exists_generator (α := (GaloisField p k)ˣ)
  have hξ : orderOf ξ = p ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξgen, Nat.card_units,
      GaloisField.card p k (by omega)]
  exact ⟨minpoly (ZMod p) (ξ : GaloisField p k), isMonicPrimitivePoly_minpoly hk hξ⟩

private lemma multigraph_rel_x_pow_eq_one_sym (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    (PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
      expectedFaceLen (p ^ k) * PresentedGroup.of 1 ^ ((1 - (p ^ k : ℤ)) * a) = 1 := by
  have hX : PresentedGroup.mk (multigraphRelators p k t μ a b c e) fgX =
      PresentedGroup.of 0 := rfl
  have hY : PresentedGroup.mk (multigraphRelators p k t μ a b c e) fgY =
      PresentedGroup.of 1 := rfl
  simpa [map_mul, map_pow, map_zpow, hX, hY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

private lemma multigraph_rel_xy_sq_sym (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    ((PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) *
      PresentedGroup.of 1) ^ 2 = 1 := by
  have hX : PresentedGroup.mk (multigraphRelators p k t μ a b c e) fgX =
      PresentedGroup.of 0 := rfl
  have hY : PresentedGroup.mk (multigraphRelators p k t μ a b c e) fgY =
      PresentedGroup.of 1 := rfl
  simpa [map_mul, map_pow, hX, hY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inl rfl)))

private lemma multigraph_closure_of_pair {rels : Set (FreeGroup (Fin 2))} :
    Subgroup.closure ({(PresentedGroup.of 0 : PresentedGroup rels),
      PresentedGroup.of 1} : Set (PresentedGroup rels)) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  induction g using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i =>
      fin_cases i
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
    | inv_of i _ =>
      rw [map_inv]
      fin_cases i
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl))
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr rfl))
    | mul w₁ w₂ h₁ h₂ =>
      rw [map_mul]
      exact Subgroup.mul_mem _ h₁ h₂

private def presentedGroupEquivOfEq {rels₁ rels₂ : Set (FreeGroup (Fin 2))} (h : rels₁ = rels₂) :
    PresentedGroup rels₁ ≃* PresentedGroup rels₂ := by
  subst h; exact MulEquiv.refl _

private lemma presentedGroupEquivOfEq_of {rels₁ rels₂ : Set (FreeGroup (Fin 2))}
    (h : rels₁ = rels₂) (i : Fin 2) :
    presentedGroupEquivOfEq h (PresentedGroup.of i) = PresentedGroup.of i := by
  subst h; rfl

private lemma closure_affineV_edgeInv_eq_top_sym {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    Subgroup.closure {affineV ξ, affineU ξ * affineV ξ} = ⊤ := by
  rw [eq_top_iff, ← closure_affineU_affineV_eq_top hξ, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [show affineU ξ = (affineU ξ * affineV ξ) * (affineV ξ)⁻¹ by group]
    exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp)

private noncomputable def affineCayleyMap (p k : ℕ) [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    PaperLib.RibbonGraph.{0} :=
  @RibbonGraph.cayleyMap (TauCeti.AffineGroup (GaloisField p k)) _
    (Fintype.ofFinite _) (Classical.decEq _)
    (affineV ξ) (affineU ξ * affineV ξ)
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ)

private lemma affineGroup_conj_unitTrans_left {F : Type*} [Field F]
    (g : TauCeti.AffineGroup F) :
    (g * (⟨Multiplicative.ofAdd (1 : F), 1⟩ : TauCeti.AffineGroup F) * g⁻¹).left.toAdd =
      (g.right : F) := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
    toAdd_mul, toAdd_ofAdd, TauCeti.affineAction_apply_toAdd, map_inv, toAdd_inv, mul_one]
  rw [← map_inv (TauCeti.affineAction F), TauCeti.affineAction_apply_toAdd,
    Units.val_inv_eq_inv_val]
  have hr : (g.right : F) ≠ 0 := g.right.ne_zero
  field_simp
  ring

private lemma isOrientablyRegularCompleteMultigraph_affineCayleyMap {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    IsOrientablyRegularCompleteMultigraph (affineCayleyMap p k ξ) (p ^ k) 1 := by
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  dsimp only [affineCayleyMap]
  have hp : p.Prime := Fact.out
  have hge2 : 2 ≤ p ^ k := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hk)
  have hgen := closure_affineV_edgeInv_eq_top_sym hξ
  have hcard : Nat.card (TauCeti.AffineGroup (GaloisField p k)) = p ^ k * (p ^ k - 1) * 1 := by
    rw [TauCeti.card_affineGroup, GaloisField.card p k (by omega), mul_one]
  have hord : orderOf (affineV ξ) = (p ^ k - 1) * 1 := by rw [orderOf_affineV hξ, mul_one]
  have hN : (Subgroup.zpowers (affineV ξ ^ (p ^ k - 1))).Normal := by
    rw [← orderOf_affineV hξ, pow_orderOf_eq_one, Subgroup.zpowers_one_eq_bot]; infer_instance
  have hv_right : (affineV ξ).right = ξ := by
    have hc := congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd)
      (conj_affineV_pow_trans hξ 1)
    rw [pow_one, pow_one, affineU_mul_affineV_mul_affineVq hξ, affineGroup_conj_unitTrans_left,
      pow_one] at hc
    exact Units.ext hc
  have hright_inj : ∀ a b : TauCeti.AffineGroup (GaloisField p k),
      a ∈ Subgroup.zpowers (affineV ξ) → b ∈ Subgroup.zpowers (affineV ξ) →
      a.right = b.right → a = b := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ hr
    have hdiff : SemidirectProduct.rightHom (affineV ξ ^ (m - n)) = 1 := by
      rw [zpow_sub, map_mul, map_inv]
      change (affineV ξ ^ m).right * ((affineV ξ ^ n).right)⁻¹ = 1; rw [hr, mul_inv_cancel]
    rw [map_zpow] at hdiff; change ((affineV ξ).right) ^ (m - n) = 1 at hdiff
    rw [hv_right] at hdiff
    have hv1 : affineV ξ ^ (m - n) = 1 := by
      rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_affineV hξ, ← hξ]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hdiff
    exact eq_of_mul_inv_eq_one (by simpa [zpow_sub] using hv1)
  have hz_not : affineU ξ * affineV ξ ∉ Subgroup.zpowers (affineV ξ) := fun hmem ↦ by
    have heq : Subgroup.zpowers (affineV ξ) = ⊤ := top_unique <| by
      rw [← hgen, Subgroup.closure_le]
      rintro g (rfl | rfl); exacts [Subgroup.mem_zpowers _, hmem]
    have hcard_eq : Nat.card (TauCeti.AffineGroup (GaloisField p k)) =
        Nat.card (Subgroup.zpowers (affineV ξ)) := by
      rw [heq, Nat.card_congr Subgroup.topEquiv.toEquiv]
    rw [hcard, mul_one, Nat.card_zpowers, orderOf_affineV hξ] at hcard_eq
    have hlt : 1 * (p ^ k - 1) < p ^ k * (p ^ k - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  refine isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ) hgen hge2 le_rfl hcard hord hN hz_not
    fun m₁ m₂ hm₁ hm₂ hmem ↦ ?_
  set v := affineV ξ; set z := affineU ξ * affineV ξ
  set h : TauCeti.AffineGroup (GaloisField p k) := v ^ ((m₂ : ℤ) - m₁)
  have hh_mem : h ∈ Subgroup.zpowers v := Subgroup.zpow_mem_zpowers v _
  have hh'_mem : z⁻¹ * h * z ∈ Subgroup.zpowers v := by
    rwa [show (v ^ m₁ * z)⁻¹ * (v ^ m₂ * z) = z⁻¹ * h * z by
      dsimp only [h]; rw [zpow_sub, zpow_natCast, zpow_natCast]; group] at hmem
  have hcomm_z : z⁻¹ * h * z = h := hright_inj _ _ hh'_mem hh_mem <| by
    change SemidirectProduct.rightHom (z⁻¹ * h * z) = SemidirectProduct.rightHom h
    rw [map_mul, map_mul, map_inv, mul_comm (SemidirectProduct.rightHom z)⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  have hcenter : h ∈ Subgroup.center (TauCeti.AffineGroup (GaloisField p k)) := by
    rw [Subgroup.mem_center_iff]; intro g
    have hle : (⊤ : Subgroup (TauCeti.AffineGroup (GaloisField p k))) ≤
        Subgroup.centralizer {h} := by
      rw [← hgen, Subgroup.closure_le]
      rintro w (rfl | rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ rfl
        dsimp only [h]; rw [← zpow_one_add, ← zpow_add_one, add_comm]
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ rfl
        simpa [mul_assoc] using congrArg (z * ·) hcomm_z
    exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top g)) h rfl).symm
  have hright1 : h.right = 1 := Units.ext <| by
    rw [← affineGroup_conj_unitTrans_left h,
      ← Subgroup.mem_center_iff.mp hcenter ⟨Multiplicative.ofAdd (1 : GaloisField p k), 1⟩,
      mul_inv_cancel_right]; simp
  have hh1 : h = 1 := hright_inj h 1 hh_mem (Subgroup.one_mem _) hright1
  have hpow_eq : v ^ m₁ = v ^ m₂ :=
    (eq_of_mul_inv_eq_one (by simpa [h, zpow_sub] using hh1)).symm
  have hmod := pow_eq_pow_iff_modEq.mp hpow_eq
  rw [orderOf_affineV hξ] at hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hmod

private lemma affineCayleyMap_iso_iff {p k : ℕ} [Fact p.Prime] {ξ₁ ξ₂ : (GaloisField p k)ˣ}
    (hξ₁ : orderOf ξ₁ = p ^ k - 1) (hξ₂ : orderOf ξ₂ = p ^ k - 1) :
    Nonempty ((affineCayleyMap p k ξ₁).Iso (affineCayleyMap p k ξ₂)) ↔
      minpoly (ZMod p) (ξ₁ : GaloisField p k) = minpoly (ZMod p) (ξ₂ : GaloisField p k) := by
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  dsimp only [affineCayleyMap]
  rw [cayleyMap_iso_iff_face_vertex _ _ (closure_affineV_edgeInv_eq_top_sym hξ₁) _ _,
    mul_inv_cancel_right, mul_inv_cancel_right]
  exact exists_mulAut_affine_iff_minpoly_eq hξ₁ hξ₂

private lemma isTISubgroup_zpowers_vertexGen_sym {M : RibbonGraph.{u}} {r : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r 1) (d₀ : M.D) :
    TauCeti.IsTISubgroup (Subgroup.zpowers (M.vertexGen hM.1 d₀)) := by
  rw [TauCeti.isTISubgroup_iff]
  intro g x hg hx hgx
  let v₀ := M.vertexOf d₀
  let v₁ := autVertexAct M g⁻¹ v₀
  have hv₀₁ : v₀ ≠ v₁ := fun heq ↦ hg <| by
    have hginv : g⁻¹ ∈ Subgroup.zpowers (M.vertexGen hM.1 d₀) :=
      (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ g⁻¹).mp heq.symm
    exact inv_inv g ▸ inv_mem hginv
  have hx0 : autVertexAct M x v₀ = v₀ :=
    (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ x).mpr hx
  have hx1 : autVertexAct M x v₁ = v₁ := by
    have h1 : autVertexAct M (g * x * g⁻¹) v₀ = v₀ :=
      (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr hgx
    have h2 := congrArg (autVertexAct M g⁻¹) h1
    rw [← autVertexAct_mul, show g⁻¹ * (g * x * g⁻¹) = x * g⁻¹ by group, autVertexAct_mul] at h2
    exact h2
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hM.2.2.2 v₀ v₁ hv₀₁)
  have hd_mem : d ∈ Finset.univ.filter fun d' : M.D ↦
      M.vertexOf d' = v₀ ∧ M.vertexOf (M.edgeRev d') = v₁ := hd ▸ Finset.mem_singleton_self d
  have hdv := (Finset.mem_filter.mp hd_mem).2
  have hxd_mem : x.dart d ∈ ({d} : Finset M.D) := hd ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
     by rw [← autVertexAct_vertexOf, hdv.1, hx0],
     by rw [← x.map_edgeRev, ← autVertexAct_vertexOf, hdv.2, hx1]⟩
  exact hM.1.isConnected.aut_eq_one_of_dart_apply_eq (Finset.mem_singleton.mp hxd_mem)

private lemma exists_quotient_affine_equiv_sym {M : RibbonGraph.{u}} {p k t : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) (d₀ : M.D)
    [hN : (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (p ^ k - 1))).Normal] :
    Nonempty ((M.Aut ⧸ Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (p ^ k - 1))) ≃*
      TauCeti.AffineGroup (GaloisField p k)) := by
  classical
  set y := M.vertexGen hM.1 d₀
  set z := M.edgeInv hM.1 d₀
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  let _ : Fintype (M.Aut ⧸ N) := Fintype.ofFinite _
  have hmkz_ne : (QuotientGroup.mk z : M.Aut ⧸ N) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact edgeInv_notMem_zpowers_vertexGen_pow hM d₀
  have hmkz_sq : (QuotientGroup.mk z : M.Aut ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, M.edgeInv_sq, QuotientGroup.mk_one]
  set MQ := RibbonGraph.cayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
    (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq
  have hMQ : IsOrientablyRegularCompleteMultigraph MQ (p ^ k) 1 :=
    quotientMap_isOrientablyRegularCompleteMultigraph hM d₀
  have hgenQ : Subgroup.closure
      ({(QuotientGroup.mk y : M.Aut ⧸ N), QuotientGroup.mk z} : Set (M.Aut ⧸ N)) = ⊤ := by
    have hm := congrArg (Subgroup.map (QuotientGroup.mk' N))
      (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀)
    simpa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] using hm
  let eAut : MQ.Aut ≃* (M.Aut ⧸ N) :=
    RibbonGraph.autMulEquivCayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
      (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq hgenQ
  let d₁ : MQ.D := (1 : M.Aut ⧸ N)
  have hyQ : orderOf (MQ.vertexGen hMQ.1 d₁) = p ^ k - 1 := by
    simpa using orderOf_vertexGen_eq_of_completeMultigraph hMQ d₁
  have hcardQ : Nat.card MQ.Aut = p ^ k * (p ^ k - 1) := by
    simpa using card_aut_eq_of_completeMultigraph hMQ
  have hzH : MQ.edgeInv hMQ.1 d₁ ∉ Subgroup.zpowers (MQ.vertexGen hMQ.1 d₁) := fun hmem ↦ by
    have hfix := (autVertexAct_eq_self_iff_mem_zpowers hMQ.1 d₁ _).mpr hmem
    rw [autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply] at hfix
    exact hMQ.2.2.1 d₁ hfix.symm
  obtain ⟨_, ψ, _, _, _, _⟩ := frobenius_cyclic_complement_affine_with_involution hk hyQ hcardQ
    (isTISubgroup_zpowers_vertexGen_sym hMQ d₁) (MQ.edgeInv_sq hMQ.1 d₁) hzH
  exact ⟨eAut.symm.trans ψ⟩

private lemma eq_of_isSelfDual_schlafliType {M : RibbonGraph.{u}} {m n : ℕ}
    (hM : M.IsRegular) (hS : SchlafliType M m n) (hSD : IsSelfDual M) : m = n := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.isConnected).1
  have hR := schlafliType_of_isRegular hM d₀
  have hm : m = orderOf (M.faceGen hM d₀) :=
    (hS.1 (M.faceOf d₀)).symm.trans (hR.1 (M.faceOf d₀))
  have hn : n = orderOf (M.vertexGen hM d₀) :=
    (hS.2 (M.vertexOf d₀)).symm.trans (hR.2 (M.vertexOf d₀))
  obtain ⟨φ, hφx, _⟩ := (isSelfDual_iff_exists_mulAut_swap hM d₀).mp hSD
  rw [hm, hn, ← φ.orderOf_eq, hφx]

end Helpers

/-! ### Section 1: Chirality and Reflexibility — Proposition 4 -/

section Chirality

/-- Every orientably-regular embedding of $K_q^{(t)}$ with $q \in \{2, 3, 4\}$ and $t \ge 1$ is
reflexible. -/
theorem isReflexible_of_le_four {M : PaperLib.RibbonGraph.{0}} {q t : ℕ}
    (hq : q = 2 ∨ q = 3 ∨ q = 4) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M q t) : M.IsReflexible := by
  rcases hq with rfl | rfl | rfl
  · have _ : NeZero t := ⟨by omega⟩
    obtain ⟨f, hf, ⟨iso⟩⟩ := dipole_exists_iso hM
    exact iso.isReflexible_iff.mpr (isReflexible_dipoleMap t f hf)
  · obtain ⟨hodd, ⟨iso⟩⟩ := triangle_exists_iso ht hM
    exact iso.isReflexible_iff.mpr (isReflexible_triangleMap hodd)
  · obtain ⟨a, e, hadm, ⟨iso⟩⟩ := orderFour_exists_iso ht hM
    exact iso.isReflexible_iff.mpr (isReflexible_orderFourMap hadm)

/-- Every orientably-regular embedding of $K_{p^k}^{(t)}$ with $p^k \ge 5$ and $t \ge 1$ is chiral
(not reflexible), in any universe `u`. -/
theorem chiral_of_five_le {M : PaperLib.RibbonGraph.{u}} {p k t : ℕ} [Fact p.Prime]
    (hq : 5 ≤ p ^ k) (_ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) : ¬ M.IsReflexible := by
  classical
  intro href
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨θ, hθx, hθy⟩ := (M.isReflexible_iff_exists_mulAut_inv_pair hM.1 d₀).mp href
  set x := M.faceGen hM.1 d₀
  set y := M.vertexGen hM.1 d₀
  set z := M.edgeInv hM.1 d₀
  set N : Subgroup M.Aut := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal := normal_zpowers_vertexGen_pow hM d₀
  let _ : Fintype (M.Aut ⧸ N) := Fintype.ofFinite _
  have hmapN : N.map θ.toMonoidHom = N := by
    rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_pow, hθy,
      inv_pow, Subgroup.zpowers_inv]
  let θQ : MulAut (M.Aut ⧸ N) := QuotientGroup.congr N N θ hmapN
  have hmkz_ne : (QuotientGroup.mk z : M.Aut ⧸ N) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact edgeInv_notMem_zpowers_vertexGen_pow hM d₀
  have hmkz_sq : (QuotientGroup.mk z : M.Aut ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, M.edgeInv_sq, QuotientGroup.mk_one]
  set MQ := RibbonGraph.cayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
    (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq
  have hMQ : IsOrientablyRegularCompleteMultigraph MQ (p ^ k) 1 :=
    quotientMap_isOrientablyRegularCompleteMultigraph hM d₀
  have hgenQ : Subgroup.closure
      ({(QuotientGroup.mk y : M.Aut ⧸ N), QuotientGroup.mk z} : Set (M.Aut ⧸ N)) = ⊤ := by
    have hm := congrArg (Subgroup.map (QuotientGroup.mk' N))
      (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀)
    simpa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] using hm
  let eAut : MQ.Aut ≃* (M.Aut ⧸ N) :=
    RibbonGraph.autMulEquivCayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
      (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq hgenQ
  have hx_eq : z * y⁻¹ = x := by
    dsimp only [x, y, z]
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀, mul_inv_cancel_right]
  have heAut_x : eAut (MQ.faceGen hMQ.1 (1 : M.Aut ⧸ N)) = QuotientGroup.mk x := by
    rw [RibbonGraph.autMulEquivCayleyMap_faceGen, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      hx_eq]
  have heAut_y : eAut (MQ.vertexGen hMQ.1 (1 : M.Aut ⧸ N)) = QuotientGroup.mk y :=
    RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  have hMQ_refl : MQ.IsReflexible := by
    rw [MQ.isReflexible_iff_exists_mulAut_inv_pair hMQ.1 (1 : M.Aut ⧸ N)]
    refine ⟨(eAut.trans θQ).trans eAut.symm, ?_, ?_⟩
    · change eAut.symm (θQ (eAut _)) = _
      rw [heAut_x]
      change eAut.symm (QuotientGroup.mk (θ x)) = _
      rw [hθx, QuotientGroup.mk_inv, map_inv, eAut.symm_apply_eq.mpr heAut_x.symm]
    · change eAut.symm (θQ (eAut _)) = _
      rw [heAut_y]
      change eAut.symm (QuotientGroup.mk (θ y)) = _
      rw [hθy, QuotientGroup.mk_inv, map_inv, eAut.symm_apply_eq.mpr heAut_y.symm]
  exact james_jones_chiral_of_five_le hq hMQ hMQ_refl

/-- **Proposition 4**: an orientably-regular embedding of $K_r^{(t)}$
($r \ge 2$, $t \ge 1$) is reflexible if and only if $r \le 4$. -/
theorem prop_refl {M : PaperLib.RibbonGraph.{0}} {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M r t) : M.IsReflexible ↔ r ≤ 4 := by
  obtain ⟨p, k, hp, _, rfl⟩ := primePow_of_orientablyRegularCompleteMultigraph hr ht hM
  have _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro href
    by_contra hgt
    exact chiral_of_five_le (by omega) ht hM href
  · intro hle
    exact isReflexible_of_le_four (by omega) ht hM

/-- **Proposition 4 (explicit case breakdown)**: all orientably-regular
embeddings of $K_q^{(t)}$ are reflexible for $q \in \{2, 4\}$ ($t \ge 1$) and $q = 3$ ($t$ odd),
and chiral for every even prime power $q \ge 8$ ($t \ge 1$) and every odd prime power $q \ge 5$
($t$ odd). -/
theorem prop_refl_cases :
    (∀ {M : PaperLib.RibbonGraph.{0}} {q t : ℕ},
      ((q = 2 ∨ q = 4) ∧ 1 ≤ t ∨ q = 3 ∧ Odd t) →
      IsOrientablyRegularCompleteMultigraph M q t → M.IsReflexible) ∧
    (∀ {M : PaperLib.RibbonGraph.{0}} {q t : ℕ},
      ((Even q ∧ 8 ≤ q ∧ 1 ≤ t) ∨ (Odd q ∧ 5 ≤ q ∧ Odd t)) →
      IsOrientablyRegularCompleteMultigraph M q t → ¬ M.IsReflexible) := by
  refine ⟨fun h hM ↦ ?_, fun h hM ↦ ?_⟩
  · rcases h with ⟨hq, ht⟩ | ⟨rfl, ht⟩
    · exact isReflexible_of_le_four (by rcases hq with rfl | rfl <;> simp) ht hM
    · exact isReflexible_of_le_four (Or.inr (Or.inl rfl)) ht.pos hM
  · rcases h with ⟨_, hq, ht⟩ | ⟨_, hq, ht⟩
    · exact fun href ↦ by have := (prop_refl (by omega) ht hM).mp href; omega
    · exact fun href ↦ by have := (prop_refl (by omega) ht.pos hM).mp href; omega

end Chirality

/-! ### Section 2: Self-Duality — Proposition 5 -/

section SelfDuality

private lemma primePow_eq_five_or_nine_of_selfDual_admissible
    {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ)
    {a b c : ℤ} {e : ℕ → ℤ} (hadm : IsAdmissibleMultigraphParams p k t μ a b c e)
    (hfl : expectedFaceLen (p ^ k) = p ^ k - 1)
    (ha2 : (a : ZMod t) ^ 2 = 1)
    (hSD : IsSelfDual (multigraphCayleyMap hq hμ hadm)) :
    p ^ k = 5 ∨ p ^ k = 9 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set μ := minpoly (ZMod p) (ξ : GaloisField p k)
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  set x : G := PresentedGroup.of 0
  set y : G := PresentedGroup.of 1
  set N : Subgroup G := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  obtain ⟨d₀, φ, hφx, hφy, _⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ hadm
  have hM := (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm).1
  obtain ⟨ψ, hψx, hψy⟩ := (isSelfDual_iff_exists_mulAut_swap hM d₀).mp hSD
  let θ : MulAut G := (φ.symm.trans ψ).trans φ
  have hθx : θ x = y := by
    change φ (ψ (φ.symm (PresentedGroup.of 0))) = PresentedGroup.of 1
    rw [← hφx, MulEquiv.symm_apply_apply, hψx, hφy]
  have hθy : θ y = x := by
    change φ (ψ (φ.symm (PresentedGroup.of 1))) = PresentedGroup.of 0
    rw [← hφy, MulEquiv.symm_apply_apply, hψy, hφx]
  have hrel := multigraph_rel_x_pow_eq_one_sym p k t μ a b c e
  rw [hfl] at hrel
  have hxpow : x ^ (p ^ k - 1) = (y ^ (p ^ k - 1)) ^ a := by
    have h1 := eq_inv_of_mul_eq_one_left hrel
    dsimp only [x, y]
    rw [h1, ← zpow_neg, ← zpow_natCast (PresentedGroup.of 1 : G) (p ^ k - 1), ← zpow_mul]
    congr 1
    zify [show 1 ≤ p ^ k by omega]
    ring
  have hyord : orderOf y = (p ^ k - 1) * t := (thm_Gpt_converse hq hμ hadm).2
  have hyqt : (y ^ (p ^ k - 1)) ^ (t : ℤ) = 1 := by
    rw [zpow_natCast, ← pow_mul, ← hyord, pow_orderOf_eq_one]
  have hdvd_a2 : (t : ℤ) ∣ a ^ 2 - 1 := by
    have h0 : ((a ^ 2 - 1 : ℤ) : ZMod t) = 0 := by push_cast; rw [ha2, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - 1) t).mp h0
  obtain ⟨m, hm⟩ := hdvd_a2
  have hypow : (x ^ (p ^ k - 1)) ^ a = y ^ (p ^ k - 1) := by
    rw [hxpow, ← zpow_mul, show a * a = 1 + (t : ℤ) * m by linear_combination hm,
      zpow_add, zpow_one, zpow_mul, hyqt, one_zpow, mul_one]
  have hN_eq : Subgroup.zpowers (x ^ (p ^ k - 1)) = N := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.zpowers_le, hxpow]
      exact Subgroup.zpow_mem_zpowers (y ^ (p ^ k - 1)) a
    · rw [Subgroup.zpowers_le, ← hypow]
      exact Subgroup.zpow_mem_zpowers (x ^ (p ^ k - 1)) a
  have hmapN : N.map θ.toMonoidHom = N := by
    rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_pow, hθy,
      hN_eq]
  let θQ : MulAut (G ⧸ N) := QuotientGroup.congr N N θ hmapN
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) μ a b c e).trans (simplePresEquivAffine hk hξ)
  have heQ0 : eQ (QuotientGroup.mk x) = affineU ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) μ a b c e (QuotientGroup.mk x)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero]
  have heQ1 : eQ (QuotientGroup.mk y) = affineV ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) μ a b c e (QuotientGroup.mk y)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  refine (exists_mulAut_swap_affine_iff hq hξ).mp ⟨(eQ.symm.trans θQ).trans eQ, ?_, ?_⟩
  · change eQ (θQ (eQ.symm (affineU ξ))) = affineV ξ
    rw [← heQ0, MulEquiv.symm_apply_apply]
    change eQ (QuotientGroup.mk (θ x)) = affineV ξ
    rw [hθx, heQ1]
  · change eQ (θQ (eQ.symm (affineV ξ))) = affineU ξ
    rw [← heQ1, MulEquiv.symm_apply_apply]
    change eQ (QuotientGroup.mk (θ y)) = affineU ξ
    rw [hθy, heQ0]

private lemma isSelfDual_mapM2_of_five_or_nine {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (hq59 : p ^ k = 5 ∨ p ^ k = 9) (ht_odd : Odd t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    IsSelfDual (mapM2 hq ht_odd hμ) := by
  classical
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  have hmod : p ^ k % 4 = 1 := by rcases hq59 with h | h <;> omega
  have hne : ¬ Even (p ^ k) := fun ⟨u, hu⟩ ↦ by omega
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set μ := minpoly (ZMod p) (ξ : GaloisField p k)
  let hadm := isAdmissible_M2 (p := p) (k := k) ht_odd μ
  set a_val : ℤ := if Even (p ^ k) then (-1 : ℤ)
    else if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1
  set b_val : ℤ := if Even (p ^ k) then (0 : ℤ) else (((p + t) / 2 : ℕ) : ℤ)
  set c_val : ℤ := if Even (p ^ k) then (0 : ℤ)
    else (coeffLiftSum k μ : ℤ) * (((t + 1) / 2 : ℕ) : ℤ)
  have ha_eq : a_val = -1 := by simp [a_val, hne, show p ^ k % 4 ≠ 3 by omega]
  set G := PresentedGroup (multigraphRelators p k t μ a_val b_val c_val (fun _ ↦ 0))
  set x : G := PresentedGroup.of 0; set y : G := PresentedGroup.of 1
  set N : Subgroup G := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a_val b_val c_val _)
  obtain ⟨hcardG, _⟩ := thm_Gpt_converse hq hμ hadm
  have _ : Finite G := Nat.finite_of_card_ne_zero <| by
    rw [hcardG]; exact (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ht_odd.pos).ne'
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  obtain ⟨d₀, φ, hφx, hφy, _⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ hadm
  have hM := isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm
  have hS : SchlafliType (multigraphCayleyMap hq hμ hadm) ((p ^ k - 1) * t) ((p ^ k - 1) * t) := by
    simpa [mapM2_def] using (table1_row4 hq hmod ht_odd hμ).1
  have hord_x : orderOf x = (p ^ k - 1) * t := by
    dsimp only [x]; rw [← hφx, φ.orderOf_eq]
    exact ((schlafliType_of_isRegular hM.1 d₀).1 (RibbonGraph.faceOf _ d₀)).symm.trans
      (hS.1 (RibbonGraph.faceOf _ d₀))
  have hrel := multigraph_rel_x_pow_eq_one_sym p k t μ a_val b_val c_val (fun _ ↦ 0)
  have hexp : (1 - (p ^ k : ℤ)) * a_val = ((p ^ k - 1 : ℕ) : ℤ) := by
    rw [ha_eq]; zify [show 1 ≤ p ^ k by omega]; ring
  rw [expectedFaceLen_of_mod_four_eq_one hmod, hexp, zpow_natCast] at hrel
  have hxpow : x ^ (p ^ k - 1) = (y ^ (p ^ k - 1))⁻¹ := eq_inv_of_mul_eq_one_left hrel
  have hNx : Subgroup.zpowers (x ^ (p ^ k - 1)) = N := by rw [hxpow, Subgroup.zpowers_inv]
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) μ a_val b_val c_val _).trans
      (simplePresEquivAffine hk hξ)
  let π : G →* TauCeti.AffineGroup (GaloisField p k) := eQ.toMonoidHom.comp (QuotientGroup.mk' N)
  have hπx : π x = affineU ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) μ a_val b_val c_val _ (QuotientGroup.mk x)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero]
  have hπy : π y = affineV ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) μ a_val b_val c_val _ (QuotientGroup.mk y)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  obtain ⟨ψ, hψU, hψV⟩ := (exists_mulAut_swap_affine_iff hq hξ).mpr hq59
  let π' : G →* TauCeti.AffineGroup (GaloisField p k) := ψ.toMonoidHom.comp π
  have hπ'ker : π'.ker = Subgroup.zpowers (x ^ (p ^ k - 1)) := by rw [hNx]; ext g; simp [π', π, eQ]
  have hπ'x : π' x = affineV ξ := by change ψ (π x) = _; rw [hπx, hψU]
  have hπ'y : π' y = affineU ξ := by change ψ (π y) = _; rw [hπy, hψV]
  have hπ'yx : π' (y * x) = affineU ξ * affineV ξ := by rw [map_mul, hπ'y, hπ'x]
  have hyx_ne : y * x ≠ 1 := fun h1 ↦
    affineU_mul_affineV_ne_one ξ (by simpa [hπ'yx] using congrArg π' h1)
  have hyx_sq : (y * x) ^ 2 = 1 := by
    have hxy2 : (x * y) ^ 2 = 1 := multigraph_rel_xy_sq_sym p k t μ a_val b_val c_val _
    rw [show y * x = y * (x * y) * y⁻¹ by group, conj_pow, hxy2]; group
  have hgen' : Subgroup.closure ({x, y * x} : Set G) = ⊤ := by
    rw [eq_top_iff, ← multigraph_closure_of_pair (rels := multigraphRelators p k t μ a_val b_val
      c_val (fun _ ↦ 0)), Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · simpa [y] using Subgroup.mul_mem _ (Subgroup.subset_closure (by simp : y * x ∈ {x, y * x}))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : x ∈ {x, y * x})))
  set Mstar := RibbonGraph.cayleyMap x (y * x) hyx_ne hyx_sq
  have hπ'z_ne : π' (y * x) ≠ 1 := hπ'yx.symm ▸ affineU_mul_affineV_ne_one ξ
  have hπ'z_sq : π' (y * x) ^ 2 = 1 := hπ'yx.symm ▸ affineU_mul_affineV_sq ξ
  have hQ_iso : (RibbonGraph.cayleyMap (π' x) (π' (y * x)) hπ'z_ne hπ'z_sq).Iso
      (affineCayleyMap p k ξ) :=
    { dart := Equiv.refl _
      map_rot := fun g ↦ by
        let g' : TauCeti.AffineGroup (GaloisField p k) := g
        change g' * π' x = g' * affineV ξ; rw [hπ'x]
      map_edgeRev := fun g ↦ by
        let g' : TauCeti.AffineGroup (GaloisField p k) := g
        change g' * π' (y * x) = g' * (affineU ξ * affineV ξ); rw [hπ'yx] }
  have hMstar : IsOrientablyRegularCompleteMultigraph Mstar (p ^ k) t :=
    isOrientablyRegularCompleteMultigraph_cayleyMap_of_quotientHom hyx_ne hyx_sq hgen'
      (by omega) ht_odd.pos hcardG hord_x π' hπ'ker hπ'z_ne hπ'z_sq
      ((isOrientablyRegularCompleteMultigraph_iff_of_iso hQ_iso (p ^ k) 1).mpr
        (isOrientablyRegularCompleteMultigraph_affineCayleyMap hk hξ))
  obtain ⟨μ', hμ', hcan⟩ := multigraph_exists_iso_canonical hq ht_odd.pos hMstar
  have hiso' : Nonempty (Mstar.Iso (mapM2 hq ht_odd hμ')) := by
    rcases hcan with ⟨_, h⟩ | ⟨hev, _⟩; exacts [h, absurd hev hne]
  obtain ⟨ξ', hξ', rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ'
  set μ' := minpoly (ZMod p) (ξ' : GaloisField p k)
  let eAutS : Mstar.Aut ≃* G := RibbonGraph.autMulEquivCayleyMap x (y * x) hyx_ne hyx_sq hgen'
  have heAutS_x : eAutS (Mstar.faceGen hMstar.1 (1 : G)) = y := by
    rw [RibbonGraph.autMulEquivCayleyMap_faceGen, mul_inv_cancel_right]
  have heAutS_y : eAutS (Mstar.vertexGen hMstar.1 (1 : G)) = x :=
    RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  rw [mapM2_def, iso_multigraphCayleyMap_iff hMstar.1 (1 : G) hq hμ' (isAdmissible_M2 ht_odd μ')]
    at hiso'
  obtain ⟨Φ₀, hΦ₀x, hΦ₀y⟩ := hiso'
  let Φ := eAutS.symm.trans Φ₀
  have hΦy : Φ y = PresentedGroup.of 0 := by
    change Φ₀ (eAutS.symm y) = _; rw [← heAutS_x, MulEquiv.symm_apply_apply, hΦ₀x]
  have hΦx : Φ x = PresentedGroup.of 1 := by
    change Φ₀ (eAutS.symm x) = _; rw [← heAutS_y, MulEquiv.symm_apply_apply, hΦ₀y]
  set G' := PresentedGroup (multigraphRelators p k t μ' a_val b_val
    (if Even (p ^ k) then (0 : ℤ) else (coeffLiftSum k μ' : ℤ) * (((t + 1) / 2 : ℕ) : ℤ))
    (fun _ ↦ 0))
  set N' : Subgroup G' := Subgroup.zpowers ((PresentedGroup.of 1 : G') ^ (p ^ k - 1))
  have : N'.Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ' _ _ _ _)
  have hmapN : N.map Φ.toMonoidHom = N' := by
    rw [← hNx, MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_pow, hΦx]
  let ΦQ : (G ⧸ N) ≃* (G' ⧸ N') := QuotientGroup.congr N N' Φ hmapN
  let eQ' : (G' ⧸ N') ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) μ' _ _ _ _).trans (simplePresEquivAffine hk hξ')
  let eQswap : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) := eQ.trans ψ
  have hμ_eq : μ = μ' := by
    refine (exists_mulAut_affine_iff_minpoly_eq hξ hξ').mp
      ⟨(eQswap.symm.trans ΦQ).trans eQ', ?_, ?_⟩
    · have h1 : eQswap (QuotientGroup.mk y) = affineU ξ := hπ'y
      change eQ' (ΦQ (eQswap.symm (affineU ξ))) = affineU ξ'
      rw [← h1, MulEquiv.symm_apply_apply]
      change eQ' (QuotientGroup.mk (Φ y)) = affineU ξ'; rw [hΦy]
      change simplePresEquivAffine hk hξ'
        (multigraphQuotientSimpleEquiv (t := t) μ' _ _ _ _ (QuotientGroup.mk (PresentedGroup.of 0)))
          = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero]
    · have h1 : eQswap (QuotientGroup.mk x) = affineV ξ := hπ'x
      change eQ' (ΦQ (eQswap.symm (affineV ξ))) = affineV ξ'
      rw [← h1, MulEquiv.symm_apply_apply]
      change eQ' (QuotientGroup.mk (Φ x)) = affineV ξ'; rw [hΦx]
      change simplePresEquivAffine hk hξ'
        (multigraphQuotientSimpleEquiv (t := t) μ' _ _ _ _ (QuotientGroup.mk (PresentedGroup.of 1)))
          = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  have hrels : multigraphRelators p k t μ' a_val b_val
      (if Even (p ^ k) then (0 : ℤ) else (coeffLiftSum k μ' : ℤ) * (((t + 1) / 2 : ℕ) : ℤ))
      (fun _ ↦ 0) = multigraphRelators p k t μ a_val b_val c_val (fun _ ↦ 0) := by
    dsimp only [c_val]; rw [hμ_eq]
  let θ : MulAut G := Φ.trans (presentedGroupEquivOfEq hrels)
  have hθx : θ x = y := by
    change presentedGroupEquivOfEq hrels (Φ x) = y
    rw [hΦx]; exact presentedGroupEquivOfEq_of hrels 1
  have hθy : θ y = x := by
    change presentedGroupEquivOfEq hrels (Φ y) = x
    rw [hΦy]; exact presentedGroupEquivOfEq_of hrels 0
  rw [mapM2_def, isSelfDual_iff_exists_mulAut_swap hM.1 d₀]
  exact ⟨(φ.trans θ).trans φ.symm,
    by change φ.symm (θ (φ _)) = _; rw [hφx, hθx, φ.symm_apply_eq.mpr hφy.symm],
    by change φ.symm (θ (φ _)) = _; rw [hφy, hθy, φ.symm_apply_eq.mpr hφx.symm]⟩

/-- **Proposition 5(iii)**: for prime power $p^k > 4$ and $t \ge 1$, an
orientably-regular embedding of $K_{p^k}^{(t)}$ is self-dual if and only if $p^k \in \{5, 9\}$ and
$t$ is odd. -/
theorem isSelfDual_of_four_lt_iff {M : PaperLib.RibbonGraph.{0}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    IsSelfDual M ↔ (p ^ k = 5 ∨ p ^ k = 9) ∧ Odd t := by
  constructor
  · intro hSD
    obtain ⟨μ, hμ, hcan⟩ := multigraph_exists_iso_canonical hq ht hM
    have hq59 : p ^ k = 5 ∨ p ^ k = 9 := by
      rcases hcan with ⟨ht_odd, h2⟩ | ⟨heven, ht_ev, h0 | h1⟩
      · obtain ⟨iso⟩ := h2
        have hSD2 : IsSelfDual (mapM2 hq ht_odd hμ) := (isSelfDual_iff_of_iso iso).mp hSD
        by_cases heven : Even (p ^ k)
        · rw [mapM2_eq_mapM0_of_even hq heven ht_odd hμ, mapM0_def] at hSD2
          exact primePow_eq_five_or_nine_of_selfDual_admissible hq hμ
            (isAdmissible_M0 heven ht_odd.pos μ)
            (expectedFaceLen_of_even heven (by omega)) (by simp) hSD2
        · have hodd_mod : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
            have : p ^ k % 2 = 1 := by
              rw [Nat.even_iff] at heven; omega
            omega
          rcases hodd_mod with hmod1 | hmod3
          · rw [mapM2_def] at hSD2
            have ha2 : ((if Even (p ^ k) then (-1 : ℤ) else
                if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1 : ℤ) : ZMod t) ^ 2 = 1 := by
              simp [heven, show p ^ k % 4 ≠ 3 by omega]
            exact primePow_eq_five_or_nine_of_selfDual_admissible hq hμ
              (isAdmissible_M2 ht_odd μ)
              (expectedFaceLen_of_mod_four_eq_one hmod1) ha2 hSD2
          · have hS := (table1_row5 hq hmod3 ht_odd hμ).1
            have heq := eq_of_isSelfDual_schlafliType
              (isOrientablyRegularCompleteMultigraph_mapM2 hq ht_odd hμ).1 hS hSD2
            have hpos : 0 < (p ^ k - 1) * t := Nat.mul_pos (by omega) ht
            omega
      · obtain ⟨iso⟩ := h0
        have hSD0 : IsSelfDual (mapM0 hq heven ht hμ) := (isSelfDual_iff_of_iso iso).mp hSD
        rw [mapM0_def] at hSD0
        exact primePow_eq_five_or_nine_of_selfDual_admissible hq hμ
          (isAdmissible_M0 heven ht μ)
          (expectedFaceLen_of_even heven (by omega)) (by simp) hSD0
      · obtain ⟨iso⟩ := h1
        have hSD1 : IsSelfDual (mapM1 hq heven ht_ev ht hμ) := (isSelfDual_iff_of_iso iso).mp hSD
        have ht_mod : 4 ∣ t ∨ t % 4 = 2 := by
          obtain ⟨u, rfl⟩ := ht_ev; omega
        rcases ht_mod with h4 | h2
        · rw [mapM1_def] at hSD1
          have ha2 : ((((t / 2 : ℕ) : ℤ) - 1 : ℤ) : ZMod t) ^ 2 = 1 := by
            obtain ⟨r, rfl⟩ := h4
            rw [show 4 * r / 2 = 2 * r by omega]
            push_cast
            have h0 : ((4 * r : ℕ) : ZMod (4 * r)) = 0 := ZMod.natCast_self (4 * r)
            push_cast at h0
            linear_combination ((r : ZMod (4 * r)) - 1) * h0
          exact primePow_eq_five_or_nine_of_selfDual_admissible hq hμ
            (isAdmissible_M1 heven ht_ev ht μ)
            (expectedFaceLen_of_even heven (by omega)) ha2 hSD1
        · have hS := (table1_row3 hq heven h2 hμ).1
          have heq := eq_of_isSelfDual_schlafliType
            (isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ).1 hS hSD1
          have hpos : 0 < (p ^ k - 1) * t := Nat.mul_pos (by omega) ht
          omega
    have hne : ¬ Even (p ^ k) := fun ⟨u, hu⟩ ↦ by rcases hq59 with h | h <;> omega
    exact ⟨hq59, odd_t_of_odd_primePow_of_four_lt hq hne ht hM⟩
  · rintro ⟨hq59, ht_odd⟩
    have hne : ¬ Even (p ^ k) := fun ⟨u, hu⟩ ↦ by rcases hq59 with h | h <;> omega
    obtain ⟨μ, hμ, hcan⟩ := multigraph_exists_iso_canonical hq ht hM
    rcases hcan with ⟨_, ⟨iso⟩⟩ | ⟨hev, _⟩
    · exact (isSelfDual_iff_of_iso iso).mpr (isSelfDual_mapM2_of_five_or_nine hq hq59 ht_odd hμ)
    · exact absurd hev hne

/-- **Proposition 5**: complete self-duality characterization for all
orientably-regular embeddings of $K_r^{(t)}$ ($r \ge 2$, $t \ge 1$). -/
theorem prop_dual {M : PaperLib.RibbonGraph.{0}} {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M r t) :
    IsSelfDual M ↔
      (r = 2 ∧ ∃ (_ : NeZero t) (f : ZMod t) (hf : f ^ 2 = 1),
        Nonempty (M.Iso (dipoleMap t f hf)) ∧
        ((Even t ∧ f = 1) ∨ (8 ∣ t ∧ f = 1 + ((t / 2 : ℕ) : ZMod t)))) ∨
      (r = 4 ∧ ∃ (a e : ℤ) (hadm : IsAdmissibleOrderFour t a e),
        Nonempty (M.Iso (orderFourMap hadm)) ∧
        ((a : ZMod t) = -1 ∨ (4 ∣ t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t)) ∨
          (t % 16 = 8 ∧ ((a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨
            (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t))))) ∨
      ((r = 5 ∨ r = 9) ∧ Odd t) := by
  obtain ⟨p, k, hp, _, rfl⟩ := primePow_of_orientablyRegularCompleteMultigraph hr ht hM
  have _ : Fact p.Prime := ⟨hp⟩
  by_cases hq2 : p ^ k = 2
  · rw [hq2] at hM ⊢
    have _ : NeZero t := ⟨by omega⟩
    obtain ⟨f, hf, ⟨iso⟩⟩ := dipole_exists_iso hM
    constructor
    · intro hSD
      exact Or.inl ⟨rfl, inferInstance, f, hf, ⟨iso⟩,
        (isSelfDual_dipoleMap_iff t f hf).mp ((isSelfDual_iff_of_iso iso).mp hSD)⟩
    · rintro (⟨_, _, f', hf', ⟨iso'⟩, hcond⟩ | ⟨h4, _⟩ | ⟨h59, _⟩)
      · exact (isSelfDual_iff_of_iso iso').mpr ((isSelfDual_dipoleMap_iff t f' hf').mpr hcond)
      · omega
      · omega
  · by_cases hq3 : p ^ k = 3
    · rw [hq3] at hM ⊢
      obtain ⟨hodd, ⟨iso⟩⟩ := triangle_exists_iso ht hM
      constructor
      · intro hSD
        exact absurd ((isSelfDual_iff_of_iso iso).mp hSD) (not_isSelfDual_triangleMap hodd)
      · rintro (⟨h2, _⟩ | ⟨h4, _⟩ | ⟨h59, _⟩) <;> omega
    · by_cases hq4 : p ^ k = 4
      · rw [hq4] at hM ⊢
        obtain ⟨a, e, hadm, ⟨iso⟩⟩ := orderFour_exists_iso ht hM
        constructor
        · intro hSD
          exact Or.inr (Or.inl ⟨rfl, a, e, hadm, ⟨iso⟩,
            (isSelfDual_orderFourMap_iff hadm).mp ((isSelfDual_iff_of_iso iso).mp hSD)⟩)
        · rintro (⟨h2, _⟩ | ⟨_, a', e', hadm', ⟨iso'⟩, hcond⟩ | ⟨h59, _⟩)
          · omega
          · exact (isSelfDual_iff_of_iso iso').mpr
              ((isSelfDual_orderFourMap_iff hadm').mpr hcond)
          · omega
      · have hgt : 4 < p ^ k := by omega
        rw [isSelfDual_of_four_lt_iff hgt ht hM]
        constructor
        · exact fun h ↦ Or.inr (Or.inr h)
        · rintro (⟨h2, _⟩ | ⟨h4, _⟩ | h)
          · omega
          · omega
          · exact h

end SelfDuality

/-! ### Section 3: Rotational Powers / Wilson Orbits — Proposition 6 -/

section WilsonOrbits

private lemma zpowers_pow_eq_of_coprime_sym {G : Type*} [Group G] (g : G) {j n : ℕ}
    (hord : orderOf g = n) (hj : Nat.Coprime j n) :
    Subgroup.zpowers (g ^ j) = Subgroup.zpowers g := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers g) j)) ?_
  rw [Subgroup.zpowers_le]
  have hbez : (1 : ℤ) = (j : ℤ) * Nat.gcdA j n + (n : ℤ) * Nat.gcdB j n := by
    simpa [hj.gcd_eq_one] using Nat.gcd_eq_gcd_ab j n
  refine Subgroup.mem_zpowers_iff.mpr ⟨Nat.gcdA j n, ?_⟩
  rw [← zpow_natCast g j, ← zpow_mul]
  have h1 : g ^ ((n : ℤ) * Nat.gcdB j n) = 1 := by
    rw [zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  calc g ^ ((j : ℤ) * Nat.gcdA j n)
      = g ^ ((j : ℤ) * Nat.gcdA j n) * g ^ ((n : ℤ) * Nat.gcdB j n) := by rw [h1, mul_one]
    _ = g ^ (1 : ℤ) := by rw [← zpow_add, ← hbez]
    _ = g := zpow_one g

private def hasEdgeInvInComm (M : RibbonGraph.{u}) (hM : M.IsRegular) : Prop :=
  ∃ d₀ : M.D, M.edgeInv hM d₀ ∈ commutator M.Aut

private lemma hasEdgeInvInComm_of_eq {M N : RibbonGraph.{u}} (h : M = N)
    (hM : M.IsRegular) (hN : N.IsRegular) :
    hasEdgeInvInComm M hM ↔ hasEdgeInvInComm N hN := by
  subst h; rfl

private lemma hasEdgeInvInComm_iff_mem (M : RibbonGraph.{u}) (hM : M.IsRegular) (d₀ : M.D) :
    hasEdgeInvInComm M hM ↔ M.edgeInv hM d₀ ∈ commutator M.Aut := by
  constructor
  · rintro ⟨d₁, hd₁⟩
    let g : M.Aut := (M.autEvalEquiv hM d₁).symm d₀
    have hg : g.dart d₁ = d₀ := M.autEvalEquiv_symm_dart_apply hM d₁ d₀
    have hconj : M.edgeInv hM d₀ = g * M.edgeInv hM d₁ * g⁻¹ := by
      apply (M.autEvalEquiv hM d₀).injective
      simp only [RibbonGraph.autEvalEquiv_apply, RibbonGraph.Aut.mul_dart,
        RibbonGraph.Aut.inv_dart, M.edgeInv_dart_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      have hinv : g.dart.symm d₀ = d₁ := g.dart.symm_apply_eq.mpr hg.symm
      rw [hinv, M.edgeInv_dart_apply, g.map_edgeRev, hg]
    rw [hconj]
    exact (inferInstance : (commutator M.Aut).Normal).conj_mem _ hd₁ g
  · exact fun h ↦ ⟨d₀, h⟩

private lemma mem_commutator_iff_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G) : g ∈ commutator G ↔ e g ∈ commutator H := by
  rw [← Group.Abelianization.ker_of G, ← Group.Abelianization.ker_of H, MonoidHom.mem_ker,
    MonoidHom.mem_ker]
  exact ⟨fun h ↦ by
      simpa [Group.Abelianization.map_of] using
        congrArg (Group.Abelianization.map e.toMonoidHom) h,
    fun h ↦ by
      simpa [Group.Abelianization.map_of] using
        congrArg (Group.Abelianization.map e.symm.toMonoidHom) h⟩

private def isoAutMulEquiv_sym {M N : RibbonGraph.{u}} (f : M.Iso N) : M.Aut ≃* N.Aut where
  toFun g := (f.symm.trans g).trans f
  invFun h := (f.trans h).trans f.symm
  left_inv g := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by simp
  right_inv h := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by simp
  map_mul' g₁ g₂ := RibbonGraph.Iso.ext <| Equiv.ext fun d ↦ by simp [RibbonGraph.Aut.mul_dart]

private lemma hasEdgeInvInComm_iff_of_iso {M N : RibbonGraph.{u}} (f : M.Iso N)
    (hM : M.IsRegular) :
    hasEdgeInvInComm M hM ↔ hasEdgeInvInComm N (f.isRegular_iff.mp hM) := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.isConnected).1
  rw [hasEdgeInvInComm_iff_mem M hM d₀,
    hasEdgeInvInComm_iff_mem N (f.isRegular_iff.mp hM) (f.dart d₀),
    mem_commutator_iff_map_mulEquiv (isoAutMulEquiv_sym f)]
  have hEq : isoAutMulEquiv_sym f (M.edgeInv hM d₀) =
      N.edgeInv (f.isRegular_iff.mp hM) (f.dart d₀) := by
    apply (N.autEvalEquiv (f.isRegular_iff.mp hM) (f.dart d₀)).injective
    simpa [isoAutMulEquiv_sym, M.edgeInv_dart_apply] using f.map_edgeRev d₀
  rw [hEq]

private lemma closure_rotPower_gens {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D)
    {j : ℕ} (hj : Nat.Coprime j (orderOf (M.vertexGen hM d₀))) :
    Subgroup.closure ({M.vertexGen hM d₀ ^ j, M.edgeInv hM d₀} : Set M.Aut) = ⊤ := by
  rw [eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM d₀, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · have hmem : M.vertexGen hM d₀ ∈ Subgroup.zpowers (M.vertexGen hM d₀ ^ j) := by
      rw [zpowers_pow_eq_of_coprime_sym _ rfl hj]; exact Subgroup.mem_zpowers _
    exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) hmem
  · exact Subgroup.subset_closure (by simp)

private lemma hasEdgeInvInComm_rotPower {M : RibbonGraph.{u}} (hM : M.IsRegular) (d₀ : M.D)
    {j : ℕ} (hj : Nat.Coprime j (orderOf (M.vertexGen hM d₀))) :
    hasEdgeInvInComm (rotPower M j) (isRegular_rotPower hM d₀ hj) ↔ hasEdgeInvInComm M hM := by
  classical
  have hgen := closure_rotPower_gens hM d₀ hj
  let C := RibbonGraph.cayleyMap (M.vertexGen hM d₀ ^ j) (M.edgeInv hM d₀)
    (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀)
  have hC : C.IsRegular := RibbonGraph.isRegular_cayleyMap _ _ _ _ hgen
  let eC : C.Aut ≃* M.Aut := RibbonGraph.autMulEquivCayleyMap _ _ _ _ hgen
  rw [hasEdgeInvInComm_iff_of_iso (rotPower_iso_cayleyMap hM d₀ j) (isRegular_rotPower hM d₀ hj),
    hasEdgeInvInComm_iff_mem C hC (1 : M.Aut),
    mem_commutator_iff_map_mulEquiv eC,
    RibbonGraph.autMulEquivCayleyMap_edgeInv,
    hasEdgeInvInComm_iff_mem M hM d₀]

private lemma hasEdgeInvInComm_mapM0 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    (heven : Even (p ^ k)) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)}
    (hμ : IsMonicPrimitivePoly p k μ) :
    hasEdgeInvInComm (mapM0 hq heven ht hμ)
      (isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ).1 := by
  have hadm := isAdmissible_M0 heven ht μ
  rw [hasEdgeInvInComm_of_eq (mapM0_def hq heven ht hμ)
    (isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ).1
    (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm).1]
  obtain ⟨d₀, φ, _, _, hφz⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ hadm
  rw [hasEdgeInvInComm_iff_mem _ _ d₀, mem_commutator_iff_map_mulEquiv φ, hφz,
    ← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  set G := PresentedGroup (multigraphRelators p k t μ (-1) 0 0 (fun _ ↦ 0))
  set x : G := PresentedGroup.of 0
  set y : G := PresentedGroup.of 1
  have hrel := multigraph_rel_x_pow_eq_one_sym p k t μ (-1) 0 0 (fun _ ↦ 0)
  rw [expectedFaceLen_of_even heven (by omega)] at hrel
  have hrel' : x ^ (p ^ k - 1) * y ^ (p ^ k - 1) = 1 := by
    have hexp : (1 - (p ^ k : ℤ)) * (-1) = ((p ^ k - 1 : ℕ) : ℤ) := by
      zify [show 1 ≤ p ^ k by omega]; ring
    rw [hexp, zpow_natCast] at hrel; exact hrel
  have hxy2 : (Group.Abelianization.of (x * y)) ^ 2 = 1 := by
    rw [← map_pow, multigraph_rel_xy_sq_sym, map_one]
  obtain ⟨m, hm⟩ : Odd (p ^ k - 1) := by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩
  calc Group.Abelianization.of (x * y)
      = (Group.Abelianization.of (x * y)) ^ (2 * m + 1) := by
        rw [pow_succ, pow_mul, hxy2, one_pow, one_mul]
    _ = (Group.Abelianization.of (x * y)) ^ (p ^ k - 1) := by rw [← hm]
    _ = Group.Abelianization.of x ^ (p ^ k - 1) * Group.Abelianization.of y ^ (p ^ k - 1) := by
        rw [map_mul, mul_pow]
    _ = Group.Abelianization.of (x ^ (p ^ k - 1) * y ^ (p ^ k - 1)) := by rw [map_mul, map_pow,
      map_pow]
    _ = 1 := by rw [hrel', map_one]

private lemma not_hasEdgeInvInComm_mapM1 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    (heven : Even (p ^ k)) (ht_ev : Even t) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)}
    (hμ : IsMonicPrimitivePoly p k μ) :
    ¬ hasEdgeInvInComm (mapM1 hq heven ht_ev ht hμ)
      (isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ).1 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  have hadm := isAdmissible_M1 heven ht_ev ht μ
  rw [hasEdgeInvInComm_of_eq (mapM1_def hq heven ht_ev ht hμ)
    (isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ).1
    (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm).1]
  obtain ⟨d₀, φ, _, _, hφz⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ hadm
  rw [hasEdgeInvInComm_iff_mem _ _ d₀, mem_commutator_iff_map_mulEquiv φ, hφz,
    ← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  set G := PresentedGroup
    (multigraphRelators p k t μ (((t / 2 : ℕ) : ℤ) - 1) 0 ((t / 2 : ℕ) : ℤ) (fun _ ↦ 0))
  set x : G := PresentedGroup.of 0
  set y : G := PresentedGroup.of 1
  have hrel := multigraph_rel_x_pow_eq_one_sym p k t μ
    (((t / 2 : ℕ) : ℤ) - 1) 0 ((t / 2 : ℕ) : ℤ) (fun _ ↦ 0)
  rw [expectedFaceLen_of_even heven (by omega)] at hrel
  have hxpow : x ^ (p ^ k - 1) = y ^ (((p ^ k - 1 : ℕ) : ℤ) * (((t / 2 : ℕ) : ℤ) - 1)) := by
    dsimp only [x, y]
    rw [eq_inv_of_mul_eq_one_left hrel, ← zpow_neg]
    congr 1; zify [show 1 ≤ p ^ k by omega]; ring
  have hxy2 : (Group.Abelianization.of (x * y)) ^ 2 = 1 := by
    rw [← map_pow, multigraph_rel_xy_sq_sym, map_one]
  obtain ⟨m, hm⟩ : Odd (p ^ k - 1) := by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩
  have hval : Group.Abelianization.of (x * y) = Group.Abelianization.of y ^ ((p ^ k - 1) * (t /
    2)) := by
    calc Group.Abelianization.of (x * y)
        = (Group.Abelianization.of (x * y)) ^ (2 * m + 1) := by
          rw [pow_succ, pow_mul, hxy2, one_pow, one_mul]
      _ = (Group.Abelianization.of (x * y)) ^ (p ^ k - 1) := by rw [← hm]
      _ = Group.Abelianization.of (x ^ (p ^ k - 1)) * Group.Abelianization.of y ^ (p ^ k - 1) := by
          rw [map_mul, mul_pow, map_pow]
      _ = Group.Abelianization.of y ^ (((p ^ k - 1 : ℕ) : ℤ) * (((t / 2 : ℕ) : ℤ) - 1)) *
            Group.Abelianization.of y ^ (((p ^ k - 1 : ℕ) : ℤ)) := by
          rw [hxpow, map_zpow, zpow_natCast]
      _ = Group.Abelianization.of y ^ ((((p ^ k - 1) * (t / 2) : ℕ) : ℤ)) := by
          rw [← zpow_add]; congr 1; push_cast; ring
      _ = Group.Abelianization.of y ^ ((p ^ k - 1) * (t / 2)) := zpow_natCast _ _
  rw [hval]
  have : (Subgroup.zpowers (y ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ _ _ _ _)
  obtain ⟨ξ, hξ, hμ_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  let eQ : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) μ _ _ _ _).trans
      (by rw [← hμ_eq]; exact simplePresEquivAffine hk hξ)
  have hord_ab : orderOf (Group.Abelianization.of y) = (p ^ k - 1) * t :=
    orderOf_abelianization_of_y hk ht y (thm_Gpt_converse hq hμ hadm).2
      (multigraph_zpowers_le_center p k t μ _ _ _ _) eQ (by omega) (by omega)
  intro h1
  have hdvd : (p ^ k - 1) * t ∣ (p ^ k - 1) * (t / 2) := by
    rw [← hord_ab]; exact orderOf_dvd_of_pow_eq_one h1
  obtain ⟨r, rfl⟩ := ht_ev
  have hr : 1 ≤ r := by omega
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
  have hmul : (p ^ k - 1) * (r + r) ≤ (p ^ k - 1) * r := by
    simpa [show (r + r) / 2 = r by omega] using hle
  exact absurd hmul (not_le.mpr (Nat.mul_lt_mul_of_pos_left (by omega : r < r + r) (by omega)))

private lemma rotPower_multigraphCayleyMap_poly_eq {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ₁ μ₂ : Polynomial (ZMod p)} (hμ₁ : IsMonicPrimitivePoly p k μ₁)
    (hμ₂ : IsMonicPrimitivePoly p k μ₂)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {e₁ e₂ : ℕ → ℤ}
    (hadm₁ : IsAdmissibleMultigraphParams p k t μ₁ a₁ b₁ c₁ e₁)
    (hadm₂ : IsAdmissibleMultigraphParams p k t μ₂ a₂ b₂ c₂ e₂)
    {ξ₁ ξs : (GaloisField p k)ˣ} (hξ₁ : orderOf ξ₁ = p ^ k - 1) (hξs : orderOf ξs = p ^ k - 1)
    (hμ₁_eq : minpoly (ZMod p) (ξ₁ : GaloisField p k) = μ₁)
    {j₀ τ : ℕ} (hcop : Nat.Coprime (j₀ + (p ^ k - 1) * τ) ((p ^ k - 1) * t))
    (hsimple : Nonempty ((rotPower (affineCayleyMap p k ξ₁) j₀).Iso (affineCayleyMap p k ξs)))
    (hiso : Nonempty ((rotPower (multigraphCayleyMap hq hμ₁ hadm₁)
      (j₀ + (p ^ k - 1) * τ)).Iso (multigraphCayleyMap hq hμ₂ hadm₂))) :
    μ₂ = minpoly (ZMod p) (ξs : GaloisField p k) := by
  classical
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  obtain ⟨ξ₂, hξ₂, hμ₂_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₂
  subst hμ₁_eq; subst hμ₂_eq
  set j := j₀ + (p ^ k - 1) * τ
  set M₁ := multigraphCayleyMap hq hμ₁ hadm₁
  set M₂ := multigraphCayleyMap hq hμ₂ hadm₂
  set G₁ := PresentedGroup (multigraphRelators p k t (minpoly (ZMod p) (ξ₁ : GaloisField p k))
    a₁ b₁ c₁ e₁)
  set G₂ := PresentedGroup (multigraphRelators p k t (minpoly (ZMod p) (ξ₂ : GaloisField p k))
    a₂ b₂ c₂ e₂)
  set y₁ : G₁ := PresentedGroup.of 1
  set z₁ : G₁ := PresentedGroup.of 0 * PresentedGroup.of 1
  set y₂ : G₂ := PresentedGroup.of 1
  set z₂ : G₂ := PresentedGroup.of 0 * PresentedGroup.of 1
  have hM₁ := isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ₁ hadm₁
  have hM₂ := isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ₂ hadm₂
  obtain ⟨d₁, φ₁, _, hφ₁y, hφ₁z⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ₁ hadm₁
  obtain ⟨d₂, φ₂, _, hφ₂y, hφ₂z⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ₂ hadm₂
  have hord_y1M : orderOf (M₁.vertexGen hM₁.1 d₁) = (p ^ k - 1) * t :=
    orderOf_vertexGen_eq_of_completeMultigraph hM₁ d₁
  have hgen1 := closure_rotPower_gens hM₁.1 d₁ (hord_y1M.symm ▸ hcop)
  obtain ⟨fiso⟩ := hiso
  have hcay_iso : Nonempty ((RibbonGraph.cayleyMap (M₁.vertexGen hM₁.1 d₁ ^ j) (M₁.edgeInv hM₁.1 d₁)
      (M₁.edgeInv_ne_one hM₁.1 d₁) (M₁.edgeInv_sq hM₁.1 d₁)).Iso
      (RibbonGraph.cayleyMap (M₂.vertexGen hM₂.1 d₂) (M₂.edgeInv hM₂.1 d₂)
      (M₂.edgeInv_ne_one hM₂.1 d₂) (M₂.edgeInv_sq hM₂.1 d₂))) :=
    ⟨((rotPower_iso_cayleyMap hM₁.1 d₁ j).symm.trans fiso).trans (isoCayleyMap hM₂.1 d₂)⟩
  obtain ⟨Ψ₀, hΨ₀y, hΨ₀z⟩ :=
    (cayleyMap_iso_iff (M₁.edgeInv_ne_one hM₁.1 d₁) (M₁.edgeInv_sq hM₁.1 d₁) hgen1
      (M₂.edgeInv_ne_one hM₂.1 d₂) (M₂.edgeInv_sq hM₂.1 d₂)).mp hcay_iso
  let Φ : G₁ ≃* G₂ := (φ₁.symm.trans Ψ₀).trans φ₂
  have hΦy : Φ (y₁ ^ j) = y₂ := by
    change φ₂ (Ψ₀ (φ₁.symm (PresentedGroup.of 1 ^ j))) = PresentedGroup.of 1
    rw [← hφ₁y, ← map_pow, MulEquiv.symm_apply_apply, hΨ₀y, hφ₂y]
  have hΦz : Φ z₁ = z₂ := by
    change φ₂ (Ψ₀ (φ₁.symm (PresentedGroup.of 0 * PresentedGroup.of 1))) =
      PresentedGroup.of 0 * PresentedGroup.of 1
    rw [← hφ₁z, MulEquiv.symm_apply_apply, hΨ₀z, hφ₂z]
  set N₁ : Subgroup G₁ := Subgroup.zpowers (y₁ ^ (p ^ k - 1))
  set N₂ : Subgroup G₂ := Subgroup.zpowers (y₂ ^ (p ^ k - 1))
  have : N₁.Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a₁ b₁ c₁ e₁)
  have : N₂.Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a₂ b₂ c₂ e₂)
  have hN₁_eq : Subgroup.zpowers ((y₁ ^ j) ^ (p ^ k - 1)) = N₁ := by
    have _ : Finite G₁ := Finite.of_equiv M₁.Aut φ₁.toEquiv
    have hord_y1 : orderOf y₁ = (p ^ k - 1) * t := (thm_Gpt_converse hq hμ₁ hadm₁).2
    have hord_yq : orderOf (y₁ ^ (p ^ k - 1)) = t := by
      rw [orderOf_pow, hord_y1, Nat.gcd_eq_right (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (by omega : 0 < p ^ k - 1)]
    rw [← pow_mul, mul_comm j (p ^ k - 1), pow_mul]
    exact zpowers_pow_eq_of_coprime_sym (y₁ ^ (p ^ k - 1)) hord_yq
      (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop)
  have hmapN : N₁.map Φ.toMonoidHom = N₂ := by
    rw [← hN₁_eq, MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_pow, hΦy]
  let ΦQ : (G₁ ⧸ N₁) ≃* (G₂ ⧸ N₂) := QuotientGroup.congr N₁ N₂ Φ hmapN
  let eQ₁ : (G₁ ⧸ N₁) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) _ a₁ b₁ c₁ e₁).trans (simplePresEquivAffine hk hξ₁)
  let eQ₂ : (G₂ ⧸ N₂) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) _ a₂ b₂ c₂ e₂).trans (simplePresEquivAffine hk hξ₂)
  have heQ₁_y : eQ₁ (QuotientGroup.mk y₁) = affineV ξ₁ := by
    change simplePresEquivAffine hk hξ₁
      (multigraphQuotientSimpleEquiv (t := t) _ a₁ b₁ c₁ e₁ (QuotientGroup.mk y₁)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  have heQ₁_z : eQ₁ (QuotientGroup.mk z₁) = affineU ξ₁ * affineV ξ₁ := by
    change simplePresEquivAffine hk hξ₁
      (multigraphQuotientSimpleEquiv (t := t) _ a₁ b₁ c₁ e₁ (QuotientGroup.mk z₁)) = _
    rw [QuotientGroup.mk_mul, map_mul, map_mul, multigraphQuotientSimpleEquiv_mk_of,
      multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero,
      simplePresEquivAffine_of_one]
  have heQ₂_y : eQ₂ (QuotientGroup.mk y₂) = affineV ξ₂ := by
    change simplePresEquivAffine hk hξ₂
      (multigraphQuotientSimpleEquiv (t := t) _ a₂ b₂ c₂ e₂ (QuotientGroup.mk y₂)) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  have heQ₂_z : eQ₂ (QuotientGroup.mk z₂) = affineU ξ₂ * affineV ξ₂ := by
    change simplePresEquivAffine hk hξ₂
      (multigraphQuotientSimpleEquiv (t := t) _ a₂ b₂ c₂ e₂ (QuotientGroup.mk z₂)) = _
    rw [QuotientGroup.mk_mul, map_mul, map_mul, multigraphQuotientSimpleEquiv_mk_of,
      multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero,
      simplePresEquivAffine_of_one]
  let Ψ : MulAut (TauCeti.AffineGroup (GaloisField p k)) := (eQ₁.symm.trans ΦQ).trans eQ₂
  have hΨ_v : Ψ (affineV ξ₁ ^ j₀) = affineV ξ₂ := by
    have hvj : affineV ξ₁ ^ j = affineV ξ₁ ^ j₀ := by
      rw [pow_add, pow_mul, ← orderOf_affineV hξ₁, pow_orderOf_eq_one, one_pow, mul_one]
    rw [← hvj, ← heQ₁_y, ← map_pow, ← QuotientGroup.mk_pow]
    change eQ₂ (ΦQ (eQ₁.symm (eQ₁ (QuotientGroup.mk (y₁ ^ j))))) = affineV ξ₂
    rw [MulEquiv.symm_apply_apply]
    change eQ₂ (QuotientGroup.mk (Φ (y₁ ^ j))) = affineV ξ₂
    rw [hΦy, heQ₂_y]
  have hΨ_z : Ψ (affineU ξ₁ * affineV ξ₁) = affineU ξ₂ * affineV ξ₂ := by
    rw [← heQ₁_z]
    change eQ₂ (ΦQ (eQ₁.symm (eQ₁ (QuotientGroup.mk z₁)))) = affineU ξ₂ * affineV ξ₂
    rw [MulEquiv.symm_apply_apply]
    change eQ₂ (QuotientGroup.mk (Φ z₁)) = affineU ξ₂ * affineV ξ₂
    rw [hΦz, heQ₂_z]
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  have hrot_iso : (rotPower (affineCayleyMap p k ξ₁) j₀).Iso (affineCayleyMap p k ξ₂) :=
    { dart := Ψ.toEquiv
      map_rot := fun g ↦ by
        let g' : TauCeti.AffineGroup (GaloisField p k) := g
        change Ψ (((Equiv.mulRight (affineV ξ₁) :
          Equiv.Perm (TauCeti.AffineGroup (GaloisField p k))) ^ j₀) g') = Ψ g' * affineV ξ₂
        have hpow : ∀ n : ℕ, ((Equiv.mulRight (affineV ξ₁) :
            Equiv.Perm (TauCeti.AffineGroup (GaloisField p k))) ^ n) g' = g' * affineV ξ₁ ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ]; exact mul_assoc _ _ _
        rw [hpow, map_mul, hΨ_v]
      map_edgeRev := fun g ↦ by
        let g' : TauCeti.AffineGroup (GaloisField p k) := g
        change Ψ (g' * (affineU ξ₁ * affineV ξ₁)) = Ψ g' * (affineU ξ₂ * affineV ξ₂)
        rw [map_mul, hΨ_z] }
  obtain ⟨hs⟩ := hsimple
  exact ((affineCayleyMap_iso_iff hξs hξ₂).mp ⟨hs.symm.trans hrot_iso⟩).symm

/-- **Proposition 6 ($q = 3$)**: for every odd $t \ge 1$, the orientably-regular
embeddings of $K_3^{(t)}$ form a single Wilson orbit. -/
theorem wilsonOrbit_card_three {t : ℕ} (ht : Odd t) :
    Nat.card (Quotient (wilsonOrbitSetoid 3 t)) = 1 := by
  have _ : Unique (Quotient (wilsonOrbitSetoid 3 t)) :=
    { default := Quotient.mk (wilsonOrbitSetoid 3 t)
        (Quotient.mk (CompleteMapSetoid 3 t)
          ⟨triangleMap t ht, isOrientablyRegularCompleteMultigraph_triangleMap t ht⟩)
      uniq := fun q ↦ by
        obtain ⟨c, rfl⟩ := Quotient.exists_rep q
        obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep c
        obtain ⟨_, ⟨iso⟩⟩ := triangle_exists_iso ht.pos hM
        exact congrArg (Quotient.mk (wilsonOrbitSetoid 3 t))
          ((completeMultigraphMapClass_eq_iff _ _).mpr ⟨iso⟩) }
  exact Nat.card_unique

/-- **Proposition 6(a) ($q > 4$, odd $t$)**: for every prime power $p^k > 4$
and odd $t \ge 1$, the orientably-regular embeddings of $K_{p^k}^{(t)}$ form a single Wilson
orbit. -/
theorem wilsonOrbit_card_of_four_lt_odd {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : Odd t) :
    Nat.card (Quotient (wilsonOrbitSetoid (p ^ k) t)) = 1 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  obtain ⟨μ₀, hμ₀⟩ := exists_isMonicPrimitivePoly_sym p k hk
  obtain ⟨ξ₀, hξ₀, hμ₀_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₀
  let base : Quotient (wilsonOrbitSetoid (p ^ k) t) :=
    Quotient.mk (wilsonOrbitSetoid (p ^ k) t)
      (Quotient.mk (CompleteMapSetoid (p ^ k) t)
        ⟨mapM2 hq ht hμ₀, isOrientablyRegularCompleteMultigraph_mapM2 hq ht hμ₀⟩)
  have _ : Unique (Quotient (wilsonOrbitSetoid (p ^ k) t)) :=
    { default := base
      uniq := fun q ↦ by
        obtain ⟨c, rfl⟩ := Quotient.exists_rep q
        obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep c
        obtain ⟨μ₁, hμ₁, hcan⟩ := multigraph_exists_iso_canonical hq ht.pos hM
        have hiso₁ : Nonempty (M.Iso (mapM2 hq ht hμ₁)) := by
          rcases hcan with ⟨_, h⟩ | ⟨_, ht_ev, _⟩
          · exact h
          · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht)
        obtain ⟨iso₁⟩ := hiso₁
        obtain ⟨ξ₁, hξ₁, hμ₁_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₁
        obtain ⟨j₀, hj₀, hsimple⟩ := james_jones_wilson_single_orbit hk
          (isOrientablyRegularCompleteMultigraph_affineCayleyMap hk hξ₁)
          (isOrientablyRegularCompleteMultigraph_affineCayleyMap hk hξ₀)
        obtain ⟨τ, _, hcop⟩ :=
          exists_coprime_add_mul (d := p ^ k - 1) (t := t) (j := j₀) (by omega) ht.pos hj₀
        set j := j₀ + (p ^ k - 1) * τ
        have hR : IsOrientablyRegularCompleteMultigraph (rotPower (mapM2 hq ht hμ₁) j) (p ^ k) t :=
          isOrientablyRegularCompleteMultigraph_rotPower
            (isOrientablyRegularCompleteMultigraph_mapM2 hq ht hμ₁) hcop
        obtain ⟨μ₂, hμ₂, hcanR⟩ := multigraph_exists_iso_canonical hq ht.pos hR
        have hiso₂ : Nonempty ((rotPower (mapM2 hq ht hμ₁) j).Iso (mapM2 hq ht hμ₂)) := by
          rcases hcanR with ⟨_, h⟩ | ⟨_, ht_ev, _⟩
          · exact h
          · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht)
        have hμ₂_eq : μ₂ = μ₀ := by
          rw [← hμ₀_eq]
          exact rotPower_multigraphCayleyMap_poly_eq hq hμ₁ hμ₂
            (isAdmissible_M2 ht μ₁) (isAdmissible_M2 ht μ₂)
            hξ₁ hξ₀ hμ₁_eq hcop hsimple (by simpa [mapM2_def] using hiso₂)
        obtain ⟨iso₂⟩ := hiso₂
        have iso₂' : (rotPower (mapM2 hq ht hμ₁) j).Iso (mapM2 hq ht hμ₀) := by
          subst hμ₂_eq; exact iso₂
        dsimp only [base]
        rw [@Quotient.eq _ (wilsonOrbitSetoid (p ^ k) t)]
        change wilsonOrbitRel (p ^ k) t _ _
        rw [wilsonOrbitRel_mk_iff]
        exact ⟨j, hcop, ⟨(isoRotPower iso₁ j).trans iso₂'⟩⟩ }
  exact Nat.card_unique

/-- **Proposition 6(b) ($q > 4$, even $q$ and even $t$)**: for every even prime
power $p^k > 4$ and even $t \ge 2$, the orientably-regular embeddings of $K_{p^k}^{(t)}$ form
exactly $2$ Wilson orbits (separated by whether the edge involution lies in the commutator
subgroup). -/
theorem wilsonOrbit_card_of_four_lt_even {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (heven : Even (p ^ k)) (ht_ev : Even t) (ht : 1 ≤ t) :
    Nat.card (Quotient (wilsonOrbitSetoid (p ^ k) t)) = 2 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  obtain ⟨μ₀, hμ₀⟩ := exists_isMonicPrimitivePoly_sym p k hk
  obtain ⟨ξ₀, hξ₀, hμ₀_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₀
  let q0 : Quotient (wilsonOrbitSetoid (p ^ k) t) :=
    Quotient.mk (wilsonOrbitSetoid (p ^ k) t)
      (Quotient.mk (CompleteMapSetoid (p ^ k) t)
        ⟨mapM0 hq heven ht hμ₀, isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ₀⟩)
  let q1 : Quotient (wilsonOrbitSetoid (p ^ k) t) :=
    Quotient.mk (wilsonOrbitSetoid (p ^ k) t)
      (Quotient.mk (CompleteMapSetoid (p ^ k) t)
        ⟨mapM1 hq heven ht_ev ht hμ₀,
          isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ₀⟩)
  let f : Fin 2 → Quotient (wilsonOrbitSetoid (p ^ k) t) := ![q0, q1]
  have hne : q0 ≠ q1 := by
    intro h
    dsimp only [q0, q1] at h
    rw [@Quotient.eq _ (wilsonOrbitSetoid (p ^ k) t)] at h
    change wilsonOrbitRel (p ^ k) t _ _ at h
    rw [wilsonOrbitRel_mk_iff] at h
    obtain ⟨j, hj, ⟨iso⟩⟩ := h
    have hM0 := isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ₀
    obtain ⟨d₀⟩ := ((mapM0 hq heven ht hμ₀).isConnected_iff.mp hM0.1.isConnected).1
    have hord := orderOf_vertexGen_eq_of_completeMultigraph hM0 d₀
    have h0 := hasEdgeInvInComm_mapM0 hq heven ht hμ₀
    have hR := (hasEdgeInvInComm_rotPower hM0.1 d₀ (hord.symm ▸ hj)).mpr h0
    exact not_hasEdgeInvInComm_mapM1 hq heven ht_ev ht hμ₀
      ((hasEdgeInvInComm_iff_of_iso iso _).mp hR)
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, hne.symm], fun q ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨μ₁, hμ₁, hcan⟩ := multigraph_exists_iso_canonical hq ht hM
    have hcases : Nonempty (M.Iso (mapM0 hq heven ht hμ₁)) ∨
        Nonempty (M.Iso (mapM1 hq heven ht_ev ht hμ₁)) := by
      rcases hcan with ⟨ht_odd, _⟩ | ⟨_, _, h⟩
      · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht_odd)
      · exact h
    obtain ⟨ξ₁, hξ₁, hμ₁_eq⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₁
    obtain ⟨j₀, hj₀, hsimple⟩ := james_jones_wilson_single_orbit hk
      (isOrientablyRegularCompleteMultigraph_affineCayleyMap hk hξ₁)
      (isOrientablyRegularCompleteMultigraph_affineCayleyMap hk hξ₀)
    obtain ⟨τ, _, hcop⟩ :=
      exists_coprime_add_mul (d := p ^ k - 1) (t := t) (j := j₀) (by omega) ht hj₀
    set j := j₀ + (p ^ k - 1) * τ
    rcases hcases with h0 | h1
    · obtain ⟨iso₁⟩ := h0
      refine ⟨0, Eq.symm ?_⟩
      have hM0₁ := isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ₁
      have hR := isOrientablyRegularCompleteMultigraph_rotPower hM0₁ hcop
      obtain ⟨μ₂, hμ₂, hcanR⟩ := multigraph_exists_iso_canonical hq ht hR
      have hR0 : Nonempty ((rotPower (mapM0 hq heven ht hμ₁) j).Iso (mapM0 hq heven ht hμ₂)) := by
        rcases hcanR with ⟨ht_odd, _⟩ | ⟨_, _, h | hbad⟩
        · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht_odd)
        · exact h
        · obtain ⟨isoBad⟩ := hbad
          obtain ⟨d₁⟩ := ((mapM0 hq heven ht hμ₁).isConnected_iff.mp hM0₁.1.isConnected).1
          have hord := orderOf_vertexGen_eq_of_completeMultigraph hM0₁ d₁
          have hcR := (hasEdgeInvInComm_rotPower hM0₁.1 d₁ (hord.symm ▸ hcop)).mpr
            (hasEdgeInvInComm_mapM0 hq heven ht hμ₁)
          exact absurd ((hasEdgeInvInComm_iff_of_iso isoBad _).mp hcR)
            (not_hasEdgeInvInComm_mapM1 hq heven ht_ev ht hμ₂)
      have hμ₂_eq : μ₂ = μ₀ := by
        rw [← hμ₀_eq]
        exact rotPower_multigraphCayleyMap_poly_eq hq hμ₁ hμ₂
          (isAdmissible_M0 heven ht μ₁) (isAdmissible_M0 heven ht μ₂)
          hξ₁ hξ₀ hμ₁_eq hcop hsimple (by simpa [mapM0_def] using hR0)
      obtain ⟨iso₂⟩ := hR0
      have iso₂' : (rotPower (mapM0 hq heven ht hμ₁) j).Iso (mapM0 hq heven ht hμ₀) := by
        subst hμ₂_eq; exact iso₂
      change Quotient.mk (wilsonOrbitSetoid (p ^ k) t) _ = q0
      dsimp only [q0]
      rw [@Quotient.eq _ (wilsonOrbitSetoid (p ^ k) t)]
      change wilsonOrbitRel (p ^ k) t _ _
      rw [wilsonOrbitRel_mk_iff]
      exact ⟨j, hcop, ⟨(isoRotPower iso₁ j).trans iso₂'⟩⟩
    · obtain ⟨iso₁⟩ := h1
      refine ⟨1, Eq.symm ?_⟩
      have hM1₁ := isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ₁
      have hR := isOrientablyRegularCompleteMultigraph_rotPower hM1₁ hcop
      obtain ⟨μ₂, hμ₂, hcanR⟩ := multigraph_exists_iso_canonical hq ht hR
      have hR1 :
          Nonempty ((rotPower (mapM1 hq heven ht_ev ht hμ₁) j).Iso (mapM1 hq heven ht_ev ht hμ₂)) :=
        by
        rcases hcanR with ⟨ht_odd, _⟩ | ⟨_, _, hbad | h⟩
        · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht_odd)
        · obtain ⟨isoBad⟩ := hbad
          obtain ⟨d₁⟩ := ((mapM1 hq heven ht_ev ht hμ₁).isConnected_iff.mp hM1₁.1.isConnected).1
          have hord := orderOf_vertexGen_eq_of_completeMultigraph hM1₁ d₁
          have hcR : hasEdgeInvInComm (rotPower (mapM1 hq heven ht_ev ht hμ₁) j)
              (isRegular_rotPower hM1₁.1 d₁ (hord.symm ▸ hcop)) :=
            (hasEdgeInvInComm_iff_of_iso isoBad
              (isRegular_rotPower hM1₁.1 d₁ (hord.symm ▸ hcop))).mpr
              (hasEdgeInvInComm_mapM0 hq heven ht hμ₂)
          exact absurd ((hasEdgeInvInComm_rotPower hM1₁.1 d₁ (hord.symm ▸ hcop)).mp hcR)
            (not_hasEdgeInvInComm_mapM1 hq heven ht_ev ht hμ₁)
        · exact h
      have hμ₂_eq : μ₂ = μ₀ := by
        rw [← hμ₀_eq]
        exact rotPower_multigraphCayleyMap_poly_eq hq hμ₁ hμ₂
          (isAdmissible_M1 heven ht_ev ht μ₁) (isAdmissible_M1 heven ht_ev ht μ₂)
          hξ₁ hξ₀ hμ₁_eq hcop hsimple (by simpa [mapM1_def] using hR1)
      obtain ⟨iso₂⟩ := hR1
      have iso₂' :
          (rotPower (mapM1 hq heven ht_ev ht hμ₁) j).Iso (mapM1 hq heven ht_ev ht hμ₀) := by
        subst hμ₂_eq; exact iso₂
      change Quotient.mk (wilsonOrbitSetoid (p ^ k) t) _ = q1
      dsimp only [q1]
      rw [@Quotient.eq _ (wilsonOrbitSetoid (p ^ k) t)]
      change wilsonOrbitRel (p ^ k) t _ _
      rw [wilsonOrbitRel_mk_iff]
      exact ⟨j, hcop, ⟨(isoRotPower iso₁ j).trans iso₂'⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- For $q = 2$ and every $t \ge 1$, every orientably-regular embedding of the $t$-dipole
$K_2^{(t)}$ forms a singleton orbit under the Wilson operator. -/
theorem wilsonOrbitRel_two_iff {t : ℕ} [NeZero t] (c₁ c₂ : CompleteMultigraphMapClass 2 t) :
    wilsonOrbitRel 2 t c₁ c₂ ↔ c₁ = c₂ := by
  induction c₁ using Quotient.inductionOn with
  | h M₁ =>
    induction c₂ using Quotient.inductionOn with
    | h M₂ =>
      rw [wilsonOrbitRel_mk_iff, completeMultigraphMapClass_eq_iff]
      constructor
      · rintro ⟨j, hj, ⟨iso⟩⟩
        have hj' : Nat.Coprime j t := by simpa using hj
        obtain ⟨f, hf, ⟨iso₁⟩⟩ := dipole_exists_iso M₁.2
        obtain ⟨isoR⟩ := rotPower_dipoleMap_iso t f hf hj'
        exact ⟨iso₁.trans (isoR.symm.trans ((isoRotPower iso₁.symm j).trans iso))⟩
      · rintro ⟨iso⟩
        exact ⟨1, Nat.coprime_one_left _, ⟨by rw [rotPower_one]; exact iso⟩⟩

/-- For $q = 2$ and every $t \ge 1$, the number of Wilson orbits equals the number of isomorphism
classes of orientably-regular embeddings of $K_2^{(t)}$. -/
theorem wilsonOrbit_card_two {t : ℕ} [NeZero t] :
    Nat.card (Quotient (wilsonOrbitSetoid 2 t)) = Nat.card (CompleteMultigraphMapClass 2 t) := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (wilsonOrbitSetoid 2 t)) ?_)).symm
  refine ⟨fun c₁ c₂ h ↦ ?_, Quotient.mk_surjective⟩
  rw [@Quotient.eq _ (wilsonOrbitSetoid 2 t)] at h
  exact (wilsonOrbitRel_two_iff c₁ c₂).mp h

/-- **Proposition 6**: for every prime power $p^k > 2$ and $t \ge 1$, the
orientably-regular embeddings of $K_{p^k}^{(t)}$ form $1$ Wilson orbit if $t$ is odd, $2$ Wilson
orbits if both $p^k > 4$ and $t$ are even or if $p^k = 4$ and $t \equiv 2 \pmod 4$, and $3$ Wilson
orbits if $p^k = 4$ and $4 \mid t$. -/
theorem prop_Wil {p k t : ℕ} [Fact p.Prime] (hq : 2 < p ^ k) (ht : 1 ≤ t) :
    (Odd t → Nat.card (Quotient (wilsonOrbitSetoid (p ^ k) t)) = 1) ∧
    ((Even (p ^ k) ∧ Even t ∧ 4 < p ^ k) ∨ (p ^ k = 4 ∧ t % 4 = 2) →
      Nat.card (Quotient (wilsonOrbitSetoid (p ^ k) t)) = 2) ∧
    (p ^ k = 4 ∧ 4 ∣ t → Nat.card (Quotient (wilsonOrbitSetoid (p ^ k) t)) = 3) := by
  refine ⟨fun ht_odd ↦ ?_, fun h ↦ ?_, fun ⟨h4, hdvd⟩ ↦ ?_⟩
  · by_cases h3 : p ^ k = 3
    · rw [h3]; exact wilsonOrbit_card_three ht_odd
    · by_cases h4 : p ^ k = 4
      · rw [h4, wilsonOrbit_card_four ht]
        have hne : ¬ Even t := Nat.not_even_iff_odd.mpr ht_odd
        have h4n : ¬ 4 ∣ t := fun h ↦ hne (even_iff_two_dvd.mpr (dvd_trans (by decide) h))
        simp [hne, h4n]
      · exact wilsonOrbit_card_of_four_lt_odd (by omega) ht_odd
  · rcases h with ⟨heven, ht_ev, hq4⟩ | ⟨h4, hmod⟩
    · exact wilsonOrbit_card_of_four_lt_even hq4 heven ht_ev ht
    · rw [h4, wilsonOrbit_card_four ht]
      have h4n : ¬ 4 ∣ t := by omega
      have hev : Even t := even_iff_two_dvd.mpr (by omega)
      simp [h4n, hev]
  · rw [h4, wilsonOrbit_card_four ht]
    simp [hdvd]

end WilsonOrbits

/-! ### Section 4: Cayley Maps, Balanced Cayley Maps, Erratum 3, and $K_4^{(4)}$ Witness -/

section CayleyMaps

/-- For every prime power $p^k > 4$ and $t \ge 1$, the commutator subgroup of `M.Aut` acts
regularly on the vertices of any orientably-regular embedding `M` of $K_{p^k}^{(t)}$ (in any
universe `u`). -/
theorem isRegularVertexSubgroup_commutator_of_four_lt {M : PaperLib.RibbonGraph.{u}}
    {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    IsRegularVertexSubgroup M (commutator M.Aut) := by
  have hk : 1 ≤ k := one_le_k_of_four_lt_sym hq
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  rw [isRegularVertexSubgroup_iff_isComplement' hM.1 d₀]
  have : (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (p ^ k - 1))).Normal :=
    normal_zpowers_vertexGen_pow hM d₀
  have hN_center := zpowers_vertexGen_pow_le_center hM (by omega) d₀
  obtain ⟨e⟩ := exists_quotient_affine_equiv_sym hk hM d₀
  exact (prop_Schur_ne_two_four hk ht (M.vertexGen hM.1 d₀)
    (orderOf_vertexGen_eq_of_completeMultigraph hM d₀) hN_center e (by omega) (by omega)).2.2.2.2.2

/-- Every orientably-regular embedding of $K_{p^k}^{(t)}$ with $p^k > 4$ and $t \ge 1$ is a
balanced Cayley map (in any universe `u`). -/
theorem isBalancedCayleyMap_of_four_lt {M : PaperLib.RibbonGraph.{u}}
    {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    IsBalancedCayleyMap M :=
  ⟨commutator M.Aut, inferInstance, isRegularVertexSubgroup_commutator_of_four_lt hq ht hM⟩

/-- **Section 7 (Balanced Cayley maps for $q \notin \{2, 4\}$)**: every orientably-regular
embedding of $K_{p^k}^{(t)}$ with $k \ge 1$, $p^k \notin \{2, 4\}$, and $t \ge 1$ is a balanced
Cayley map. -/
theorem isBalancedCayleyMap_of_ne_two_four {M : PaperLib.RibbonGraph.{0}}
    {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    IsBalancedCayleyMap M := by
  have hp : p.Prime := Fact.out
  have hge2 : 2 ≤ p ^ k := calc
    2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  by_cases h3 : p ^ k = 3
  · rw [h3] at hM
    obtain ⟨hodd, ⟨iso⟩⟩ := triangle_exists_iso ht hM
    exact (isBalancedCayleyMap_iff_of_iso iso).mpr (isBalancedCayleyMap_triangleMap hodd)
  · exact isBalancedCayleyMap_of_four_lt (by omega) ht hM

/-- **Erratum 3 counterexample ($q = 2$, $t = 3$, $f = 2 \in \mathbb{Z}/3\mathbb{Z}$)**: the
orientably-regular $3$-dipole map `dipoleMap 3 2 _` on $K_2^{(3)}$ (with automorphism group
$D_3 \cong S_3$) is a Cayley map, but is neither a balanced Cayley map nor does its commutator
subgroup act regularly on vertices, refuting the blanket claim for $q \ne 4$ in Section 7. -/
theorem erratum_balanced_cayley_q_eq_two :
    let f : ZMod 3 := 2
    have hf : f ^ 2 = 1 := by decide
    let M := dipoleMap 3 f hf
    IsOrientablyRegularCompleteMultigraph M 2 3 ∧
    IsCayleyMap M ∧
    ¬ IsBalancedCayleyMap M ∧
    ¬ IsRegularVertexSubgroup M (commutator M.Aut) := by
  intro f hf M
  have hnotbal : ¬ IsBalancedCayleyMap M := by
    rw [isBalancedCayleyMap_dipoleMap_iff]
    decide
  exact ⟨isOrientablyRegularCompleteMultigraph_dipoleMap 3 f hf,
    isCayleyMap_dipoleMap 3 f hf, hnotbal,
    fun h ↦ hnotbal ⟨commutator M.Aut, inferInstance, h⟩⟩

/-- **Concrete intended-domain witness for $K_4^{(4)}$**: exhibits all $4$ pairwise non-isomorphic
orientably-regular embeddings of $K_4^{(4)}$ ($a \in \{-1, 1\}$ in Case A are balanced Cayley maps;
$a \in \{0, 2\}$ in Case B are non-Cayley maps), together with the exact enumeration of $4$
isomorphism classes and $3$ Wilson orbits. -/
theorem witness_K4_4 :
    ∃ (hA1 : IsAdmissibleOrderFourA 4 (-1) 0) (hA2 : IsAdmissibleOrderFourA 4 1 0)
      (hB1 : IsAdmissibleOrderFourB 4 0 2) (hB2 : IsAdmissibleOrderFourB 4 2 2),
      let M₁ := orderFourMap (Or.inl hA1)
      let M₂ := orderFourMap (Or.inl hA2)
      let M₃ := orderFourMap (Or.inr hB1)
      let M₄ := orderFourMap (Or.inr hB2)
      IsOrientablyRegularCompleteMultigraph M₁ 4 4 ∧
      IsOrientablyRegularCompleteMultigraph M₂ 4 4 ∧
      IsOrientablyRegularCompleteMultigraph M₃ 4 4 ∧
      IsOrientablyRegularCompleteMultigraph M₄ 4 4 ∧
      ¬ Nonempty (M₁.Iso M₂) ∧ ¬ Nonempty (M₁.Iso M₃) ∧ ¬ Nonempty (M₁.Iso M₄) ∧
      ¬ Nonempty (M₂.Iso M₃) ∧ ¬ Nonempty (M₂.Iso M₄) ∧ ¬ Nonempty (M₃.Iso M₄) ∧
      IsBalancedCayleyMap M₁ ∧ IsBalancedCayleyMap M₂ ∧
      ¬ IsCayleyMap M₃ ∧ ¬ IsCayleyMap M₄ ∧
      Nat.card (CompleteMultigraphMapClass 4 4) = 4 ∧
      Nat.card (Quotient (wilsonOrbitSetoid 4 4)) = 3 := by
  have hA1 : IsAdmissibleOrderFourA 4 (-1) 0 := ⟨by decide, Or.inl (by decide), by decide⟩
  have hA2 : IsAdmissibleOrderFourA 4 1 0 :=
    ⟨by decide, Or.inr ⟨by decide, by decide⟩, by decide⟩
  have hB1 : IsAdmissibleOrderFourB 4 0 2 :=
    ⟨by decide, by decide, Or.inl (by decide), by decide⟩
  have hB2 : IsAdmissibleOrderFourB 4 2 2 :=
    ⟨by decide, by decide, Or.inr (by decide), by decide⟩
  refine ⟨hA1, hA2, hB1, hB2,
    isOrientablyRegularCompleteMultigraph_orderFourMap (Or.inl hA1),
    isOrientablyRegularCompleteMultigraph_orderFourMap (Or.inl hA2),
    isOrientablyRegularCompleteMultigraph_orderFourMap (Or.inr hB1),
    isOrientablyRegularCompleteMultigraph_orderFourMap (Or.inr hB2),
    ?_, ?_, ?_, ?_, ?_, ?_,
    isBalancedCayleyMap_orderFourMap_caseA hA1,
    isBalancedCayleyMap_orderFourMap_caseA hA2,
    not_isCayleyMap_orderFourMap_caseB hB1,
    not_isCayleyMap_orderFourMap_caseB hB2, ?_, ?_⟩
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inl hA1) (Or.inl hA2)).mp h) (by decide)
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inl hA1) (Or.inr hB1)).mp h) (by decide)
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inl hA1) (Or.inr hB2)).mp h) (by decide)
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inl hA2) (Or.inr hB1)).mp h) (by decide)
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inl hA2) (Or.inr hB2)).mp h) (by decide)
  · intro h; exact absurd ((orderFourMap_iso_iff (Or.inr hB1) (Or.inr hB2)).mp h) (by decide)
  · rw [card_completeMultigraphMapClass_four (by decide)]; decide
  · rw [wilsonOrbit_card_four (by decide)]; decide

end CayleyMaps

end Papers.arxiv_2311_09666
