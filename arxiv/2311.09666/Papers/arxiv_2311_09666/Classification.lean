module

public import Papers.arxiv_2311_09666.MultigraphLifts
import Mathlib.RingTheory.AdjoinRoot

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
# Classification and Enumeration of Orientably-Regular $K_r^{(t)}$-Maps for $r \ge 5$

This module completes the classification and enumeration of orientably-regular embeddings of
complete multigraphs $K_r^{(t)}$ for $r \ge 5$ and $t \ge 1$ in Gyürki–Pavlíková–Širáň
(`arXiv:2311.09666`), proved entirely under standard Lean axioms:

- **Prime-power necessity (`primePow_of_orientablyRegularCompleteMultigraph`)**: every
  orientably-regular embedding of $K_r^{(t)}$ ($r \ge 2$, $t \ge 1$) has prime-power order
  $r = p^k$ ($k \ge 1$), obtained by quotienting by $N = \langle y^{r-1} \rangle$ and applying
  James–Jones (`james_jones_primePow`).
- **Presentation realization and parity obstruction (`multigraph_exists_admissible_iso`,
  `odd_t_of_odd_primePow_of_four_lt`, `multigraph_exists_iso_canonical`)**: every
  orientably-regular embedding of $K_{p^k}^{(t)}$ with $p^k > 4$ lifts a simple presentation of
  $\mathrm{AGL}(1, p^k)$ to an admissible `multigraphCayleyMap` (forcing $t$ odd whenever $p^k$
  is odd) and is isomorphic to one of `mapM0`, `mapM1`, `mapM2`.
- **Isomorphism criterion and Theorem 4**: `multigraphCayleyMap_iso_iff`,
  `mapM0_not_iso_mapM1`, the canonical family `AdmissibleTriple` / `CanonicalMapIndex` /
  `canonicalMap`, pairwise non-isomorphism (`thm_iso_nonisomorphic`), uniqueness
  (`existsUnique_canonicalMap_iso`), exact enumeration
  (`card_completeMultigraphMapClass_of_four_lt`), and combined `thm_iso`.
- **Theorem 1**: existence (`thm_intro_exists`), enumeration
  (`thm_intro_card`), and combined `thm_intro`.
- **Concrete intended-domain witnesses**: `witness_K5_3` ($K_5^{(3)}$, Schläfli type $\{12, 12\}$,
  genus $11$, $2$ isomorphism classes) and `witness_K8_2` ($K_8^{(2)}$, non-isomorphic pair of
  Schläfli types $\{14, 14\}$ / genus $21$ and $\{7, 14\}$ / genus $17$, $4$ isomorphism classes).
-/

public section

namespace Papers.arxiv_2311_09666

universe u

open PaperLib Polynomial TauCeti
open scoped PaperLib.RibbonGraph

/-! ### Section 1: Prime-Power Necessity and Lifting Presentation Realization -/

section Realization

private lemma one_le_k_of_four_lt {p k : ℕ} (hq : 4 < p ^ k) : 1 ≤ k := by
  by_contra h
  have hk0 : k = 0 := by omega
  rw [hk0, pow_zero] at hq
  omega

private lemma primePow_eq_imp {p₁ k₁ p₂ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hk₁ : 1 ≤ k₁) (heq : p₁ ^ k₁ = p₂ ^ k₂) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hdvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hp : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  subst hp
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le heq⟩

private lemma exists_isMonicPrimitivePoly (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ μ : Polynomial (ZMod p), IsMonicPrimitivePoly p k μ := by
  obtain ⟨ξ, hξgen⟩ := IsCyclic.exists_generator (α := (GaloisField p k)ˣ)
  have hξ : orderOf ξ = p ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξgen, Nat.card_units,
      GaloisField.card p k (by omega)]
  exact ⟨minpoly (ZMod p) (ξ : GaloisField p k), isMonicPrimitivePoly_minpoly hk hξ⟩

private lemma half_ne_zero_zmod {t : ℕ} (ht_ev : Even t) (ht : 1 ≤ t) :
    ((t / 2 : ℕ) : ZMod t) ≠ 0 := by
  intro h0
  have hdvd : t ∣ t / 2 := (ZMod.natCast_eq_zero_iff (t / 2) t).mp h0
  obtain ⟨m, rfl⟩ := ht_ev
  have hm : 1 ≤ m := by omega
  have hle : m + m ≤ (m + m) / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma neg_one_ne_half_sub_one_zmod {t : ℕ} (ht_ev : Even t) (ht : 1 ≤ t) :
    (-1 : ZMod t) ≠ ((t / 2 : ℕ) : ZMod t) - 1 := by
  intro h
  apply half_ne_zero_zmod ht_ev ht
  have h' : (-1 : ZMod t) + 1 = (((t / 2 : ℕ) : ZMod t) - 1) + 1 := congrArg (· + 1) h
  simpa using h'.symm

private lemma isTISubgroup_zpowers_vertexGen_simple {M : RibbonGraph.{u}} {r : ℕ}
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

/-- **Prime-power necessity**: if the complete multigraph $K_r^{(t)}$ ($r \ge 2$, $t \ge 1$)
admits an orientably-regular embedding, then $r = p^k$ for a prime $p$ and integer $k \ge 1$. -/
theorem primePow_of_orientablyRegularCompleteMultigraph {M : PaperLib.RibbonGraph.{u}} {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hM : IsOrientablyRegularCompleteMultigraph M r t) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ r = p ^ k := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  set y := M.vertexGen hM.1 d₀
  set z := M.edgeInv hM.1 d₀
  set N := Subgroup.zpowers (y ^ (r - 1))
  have : N.Normal := normal_zpowers_vertexGen_pow hM d₀
  let _ : Fintype (M.Aut ⧸ N) := Fintype.ofFinite _
  let _ : DecidableEq (M.Aut ⧸ N) := Classical.decEq _
  have hmkz_ne : (QuotientGroup.mk z : M.Aut ⧸ N) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact edgeInv_notMem_zpowers_vertexGen_pow hM d₀
  have hmkz_sq : (QuotientGroup.mk z : M.Aut ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, M.edgeInv_sq, QuotientGroup.mk_one]
  set MQ := RibbonGraph.cayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
    (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq
  have hQ : IsOrientablyRegularCompleteMultigraph MQ r 1 :=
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
  have hy : orderOf (MQ.vertexGen hQ.1 (1 : M.Aut ⧸ N)) = r - 1 := by
    simpa using orderOf_vertexGen_eq_of_completeMultigraph hQ (1 : M.Aut ⧸ N)
  have hcard : Nat.card MQ.Aut = r * (r - 1) := by
    apply Nat.eq_of_mul_eq_mul_right ht
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [← Nat.card_congr eAut.toEquiv, card_zpowers_vertexGen_pow hM d₀,
      card_aut_eq_of_completeMultigraph hM] at hmul
    exact hmul.symm
  exact frobenius_cyclic_complement_isPrimePow hr hy hcard
    (isTISubgroup_zpowers_vertexGen_simple hQ (1 : M.Aut ⧸ N))

private lemma exists_affine_equiv_of_simple {M : RibbonGraph.{u}} {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) 1) (d₀ : M.D) :
    ∃ (ξ : (GaloisField p k)ˣ) (φ : M.Aut ≃* TauCeti.AffineGroup (GaloisField p k)),
      orderOf ξ = p ^ k - 1 ∧
      φ (M.vertexGen hM.1 d₀) = affineV ξ ∧
      φ (M.edgeInv hM.1 d₀) = affineU ξ * affineV ξ ∧
      φ (M.faceGen hM.1 d₀) = affineU ξ := by
  have hy : orderOf (M.vertexGen hM.1 d₀) = p ^ k - 1 := by
    simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hcard : Nat.card M.Aut = p ^ k * (p ^ k - 1) := by
    simpa using card_aut_eq_of_completeMultigraph hM
  have hzH : M.edgeInv hM.1 d₀ ∉ Subgroup.zpowers (M.vertexGen hM.1 d₀) := fun hmem ↦ by
    have hfix := (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr hmem
    rw [autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply] at hfix
    exact hM.2.2.1 d₀ hfix.symm
  obtain ⟨ξ, φ, hξ, hφy, hφz, hφzy⟩ := frobenius_cyclic_complement_affine_with_involution hk hy
    hcard (isTISubgroup_zpowers_vertexGen_simple hM d₀) (M.edgeInv_sq hM.1 d₀) hzH
  have hface : M.edgeInv hM.1 d₀ * (M.vertexGen hM.1 d₀)⁻¹ = M.faceGen hM.1 d₀ := by
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀, mul_inv_cancel_right]
  exact ⟨ξ, φ, hξ, hφy, hφz, hface ▸ hφzy⟩

private lemma exists_quotient_affine_equiv {M : RibbonGraph.{u}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) (d₀ : M.D)
    [hN : (Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (p ^ k - 1))).Normal] :
    ∃ (ξ : (GaloisField p k)ˣ)
      (φQ : (M.Aut ⧸ Subgroup.zpowers (M.vertexGen hM.1 d₀ ^ (p ^ k - 1))) ≃*
        TauCeti.AffineGroup (GaloisField p k)),
      orderOf ξ = p ^ k - 1 ∧
      φQ (QuotientGroup.mk (M.faceGen hM.1 d₀)) = affineU ξ ∧
      φQ (QuotientGroup.mk (M.vertexGen hM.1 d₀)) = affineV ξ := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  set x := M.faceGen hM.1 d₀
  set y := M.vertexGen hM.1 d₀
  set z := M.edgeInv hM.1 d₀
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  let _ : Fintype (M.Aut ⧸ N) := Fintype.ofFinite _
  let _ : DecidableEq (M.Aut ⧸ N) := Classical.decEq _
  have hmkz_ne : (QuotientGroup.mk z : M.Aut ⧸ N) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact edgeInv_notMem_zpowers_vertexGen_pow hM d₀
  have hmkz_sq : (QuotientGroup.mk z : M.Aut ⧸ N) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, M.edgeInv_sq, QuotientGroup.mk_one]
  set MQ := RibbonGraph.cayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
    (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq
  have hMQ : IsOrientablyRegularCompleteMultigraph MQ (p ^ k) 1 :=
    quotientMap_isOrientablyRegularCompleteMultigraph hM d₀
  obtain ⟨ξ, ψ, hξ, hψy, _, hψx⟩ := exists_affine_equiv_of_simple hk hMQ (1 : M.Aut ⧸ N)
  have hgenQ : Subgroup.closure
      ({(QuotientGroup.mk y : M.Aut ⧸ N), QuotientGroup.mk z} : Set (M.Aut ⧸ N)) = ⊤ := by
    have hm := congrArg (Subgroup.map (QuotientGroup.mk' N))
      (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀)
    simpa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] using hm
  let eAut : MQ.Aut ≃* (M.Aut ⧸ N) :=
    RibbonGraph.autMulEquivCayleyMap (QuotientGroup.mk y : M.Aut ⧸ N)
      (QuotientGroup.mk z : M.Aut ⧸ N) hmkz_ne hmkz_sq hgenQ
  let φQ : (M.Aut ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) := eAut.symm.trans ψ
  have hx_eq : z * y⁻¹ = x := by
    dsimp only [x, y, z]
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀, mul_inv_cancel_right]
  have heAut_x : eAut (MQ.faceGen hMQ.1 (1 : M.Aut ⧸ N)) = QuotientGroup.mk x := by
    rw [RibbonGraph.autMulEquivCayleyMap_faceGen, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      hx_eq]
  have heAut_y : eAut (MQ.vertexGen hMQ.1 (1 : M.Aut ⧸ N)) = QuotientGroup.mk y :=
    RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  refine ⟨ξ, φQ, hξ, ?_, ?_⟩
  · change ψ (eAut.symm (QuotientGroup.mk x)) = affineU ξ
    rw [← heAut_x, MulEquiv.symm_apply_apply, hψx]
  · change ψ (eAut.symm (QuotientGroup.mk y)) = affineV ξ
    rw [← heAut_y, MulEquiv.symm_apply_apply, hψy]

private lemma multigraph_exists_presentedGroup_equiv {M : RibbonGraph.{u}} {p k t : ℕ}
    [Fact p.Prime] (hq : 4 < p ^ k) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) (d₀ : M.D) :
    ∃ (μ : Polynomial (ZMod p)), IsMonicPrimitivePoly p k μ ∧
      ∃ (a b c : ℤ) (e : ℕ → ℤ), IsAdmissibleMultigraphParams p k t μ a b c e ∧
        ∃ φ : M.Aut ≃* PresentedGroup (multigraphRelators p k t μ a b c e),
          φ (M.faceGen hM.1 d₀) = PresentedGroup.of 0 ∧
          φ (M.vertexGen hM.1 d₀) = PresentedGroup.of 1 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  set x := M.faceGen hM.1 d₀
  set y := M.vertexGen hM.1 d₀
  set z := M.edgeInv hM.1 d₀
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal := normal_zpowers_vertexGen_pow hM d₀
  have hN_center : N ≤ Subgroup.center M.Aut := zpowers_vertexGen_pow_le_center hM (by omega) d₀
  obtain ⟨ξ, φQ, hξ, hφQx, hφQy⟩ := exists_quotient_affine_equiv hq hM d₀
  set μ : Polynomial (ZMod p) := minpoly (ZMod p) (ξ : GaloisField p k)
  have hμ : IsMonicPrimitivePoly p k μ := isMonicPrimitivePoly_minpoly hk hξ
  let f : Fin 2 → M.Aut := ![x, y]
  have hfX : FreeGroup.lift f fgX = x := by simp [f]
  have hfY : FreeGroup.lift f fgY = y := by simp [f]
  have hlift_eq :
      (φQ.toMonoidHom.comp (QuotientGroup.mk' N)).comp (FreeGroup.lift f) =
      (simplePresEquivAffine hk hξ).toMonoidHom.comp
        (PresentedGroup.mk (simpleRelators p k μ)) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
      have h0 : FreeGroup.lift f (FreeGroup.of 0) = x := hfX
      change φQ (QuotientGroup.mk (FreeGroup.lift f (FreeGroup.of 0))) =
        simplePresEquivAffine hk hξ (PresentedGroup.of 0)
      rw [h0, hφQx, simplePresEquivAffine_of_zero]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
      have h1 : FreeGroup.lift f (FreeGroup.of 1) = y := hfY
      change φQ (QuotientGroup.mk (FreeGroup.lift f (FreeGroup.of 1))) =
        simplePresEquivAffine hk hξ (PresentedGroup.of 1)
      rw [h1, hφQy, simplePresEquivAffine_of_one]
  have hmemN : ∀ r ∈ simpleRelators p k μ, FreeGroup.lift f r ∈ N := fun r hr ↦ by
    have h1 := congrArg (fun g : FreeGroup (Fin 2) →* TauCeti.AffineGroup (GaloisField p k) ↦ g r)
      hlift_eq
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply] at h1
    rw [PresentedGroup.one_of_mem hr, map_one] at h1
    exact (QuotientGroup.eq_one_iff _).mp (φQ.injective (h1.trans (map_one φQ).symm))
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp
    (hmemN _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp
    (hmemN _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp
    (hmemN _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  let e : ℕ → ℤ := fun i ↦
    if h : 1 ≤ i ∧ i ≤ k - 1 then
      (Subgroup.mem_zpowers_iff.mp (hmemN _ (Or.inr ⟨i, h.1, h.2, rfl⟩))).choose
    else 0
  have he_spec : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
      (y ^ (p ^ k - 1)) ^ (e i) =
        FreeGroup.lift f
          (rcomm (fgX * fgY * fgYq (p ^ k))
            (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹)) := fun i hi1 hik ↦ by
    simp only [e, hi1, hik, and_self, ↓reduceDIte]
    exact (Subgroup.mem_zpowers_iff.mp (hmemN _ (Or.inr ⟨i, hi1, hik, rfl⟩))).choose_spec
  have hkill : ∀ (u : FreeGroup (Fin 2)) (w : ℤ),
      (y ^ (p ^ k - 1)) ^ w = FreeGroup.lift f u →
      FreeGroup.lift f (u * fgY ^ ((1 - (p ^ k : ℤ)) * w)) = 1 := fun u w hw ↦ by
    rw [map_mul, map_zpow, hfY, ← hw, ← zpow_natCast y (p ^ k - 1), ← zpow_mul, ← zpow_add,
      show ((p ^ k - 1 : ℕ) : ℤ) * w + (1 - (p ^ k : ℤ)) * w = 0 by
        zify [show 1 ≤ p ^ k by omega]; ring,
      zpow_zero]
  have hrels : ∀ r ∈ multigraphRelators p k t μ a b c e, FreeGroup.lift f r = 1 := by
    rintro r ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi1, hik, rfl⟩)
    · rw [map_pow, hfY, ← orderOf_vertexGen_eq_of_completeMultigraph hM d₀, pow_orderOf_eq_one]
    · rw [map_pow, map_mul, hfX, hfY, ← M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀,
        M.edgeInv_sq hM.1 d₀]
    · rw [map_rcomm, map_pow, hfX, hfY, rcomm_eq_one_iff_commute]
      exact Subgroup.mem_center_iff.mp (hN_center (Subgroup.mem_zpowers _)) x
    · exact hkill _ a ha
    · exact hkill _ b hb
    · exact hkill _ c hc
    · exact hkill _ (e i) (he_spec i hi1 hik)
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  let Ψ : G →* M.Aut := PresentedGroup.toGroup hrels
  have hΨ0 : Ψ (PresentedGroup.of 0) = x := PresentedGroup.toGroup.of hrels
  have hΨ1 : Ψ (PresentedGroup.of 1) = y := PresentedGroup.toGroup.of hrels
  have hsurj : Function.Surjective Ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM.1 d₀,
      Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨PresentedGroup.of 1, hΨ1⟩
    · refine ⟨PresentedGroup.of 0 * PresentedGroup.of 1, ?_⟩
      rw [map_mul, hΨ0, hΨ1, ← M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀]
  have : (Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  have hQ := multigraph_quotient_agl hk ht hμ a b c e
  have _ : Finite G := hQ.2.2.1
  have hcardG : Nat.card G = p ^ k * (p ^ k - 1) * t := le_antisymm hQ.2.2.2.1 <| by
    rw [← card_aut_eq_of_completeMultigraph hM]
    exact Nat.card_le_card_of_surjective Ψ hsurj
  have hadm : IsAdmissibleMultigraphParams p k t μ a b c e := thm_Gpt_forward hq ht hμ hcardG
  let _ : Fintype G := Fintype.ofFinite G
  have hbij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_surjective_and_card Ψ).mpr
      ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardG,
        card_aut_eq_of_completeMultigraph hM]⟩
  let Φ : G ≃* M.Aut := MulEquiv.ofBijective Ψ hbij
  refine ⟨μ, hμ, a, b, c, e, hadm, Φ.symm, ?_, ?_⟩
  · exact Φ.injective (by rw [MulEquiv.apply_symm_apply]; exact hΨ0.symm)
  · exact Φ.injective (by rw [MulEquiv.apply_symm_apply]; exact hΨ1.symm)

/-- **Parity obstruction for odd $q > 4$**: if $K_{p^k}^{(t)}$ with odd prime power $p^k > 4$
and $t \ge 1$ admits an orientably-regular embedding, then $t$ must be odd. -/
theorem odd_t_of_odd_primePow_of_four_lt {M : PaperLib.RibbonGraph.{u}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (hodd : ¬ Even (p ^ k)) (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) : Odd t := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨μ, _, a, b, c, e, hadm, _, _, _⟩ := multigraph_exists_presentedGroup_equiv hq ht hM d₀
  have h := ((isAdmissibleMultigraphParams_iff p k t μ a b c e).mp hadm).2.2
  simp only [hodd, ↓reduceIte] at h
  exact h.1

/-- **Realization as an admissible Cayley map**: every orientably-regular embedding of
$K_{p^k}^{(t)}$ ($p^k > 4$, $t \ge 1$) is isomorphic to `multigraphCayleyMap hq hμ hadm` for some
monic primitive polynomial $\mu$ and admissible parameters `(a, b, c, e)`. -/
theorem multigraph_exists_admissible_iso {M : PaperLib.RibbonGraph.{0}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : 1 ≤ t) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    ∃ (μ : Polynomial (ZMod p)) (hμ : IsMonicPrimitivePoly p k μ) (a b c : ℤ) (e : ℕ → ℤ)
      (hadm : IsAdmissibleMultigraphParams p k t μ a b c e),
      Nonempty (M.Iso (multigraphCayleyMap hq hμ hadm)) := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨μ, hμ, a, b, c, e, hadm, φ, hφx, hφy⟩ :=
    multigraph_exists_presentedGroup_equiv hq ht hM d₀
  exact ⟨μ, hμ, a, b, c, e, hadm,
    (iso_multigraphCayleyMap_iff hM.1 d₀ hq hμ hadm).mpr ⟨φ, hφx, hφy⟩⟩

/-- **Realization by canonical maps $\mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2$**: every
orientably-regular embedding of $K_{p^k}^{(t)}$ ($p^k > 4$, $t \ge 1$) is isomorphic to
`mapM2` when $t$ is odd, or to `mapM0` or `mapM1` when both $p^k$ and $t$ are even. -/
theorem multigraph_exists_iso_canonical {M : PaperLib.RibbonGraph.{0}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : 1 ≤ t) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    ∃ (μ : Polynomial (ZMod p)) (hμ : IsMonicPrimitivePoly p k μ),
      (∃ ht_odd : Odd t, Nonempty (M.Iso (mapM2 hq ht_odd hμ))) ∨
      (∃ (heven : Even (p ^ k)) (ht_ev : Even t),
        Nonempty (M.Iso (mapM0 hq heven ht hμ)) ∨
        Nonempty (M.Iso (mapM1 hq heven ht_ev ht hμ))) := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨μ, hμ, a, b, c, e, hadm, φ, hφx, hφy⟩ :=
    multigraph_exists_presentedGroup_equiv hq ht hM d₀
  refine ⟨μ, hμ, ?_⟩
  rcases (isAdmissibleMultigraphParams_iff p k t μ a b c e).mp hadm with ⟨_, he, hpar⟩
  have he0 : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e i : ZMod t) = ((fun _ : ℕ ↦ (0 : ℤ)) i : ZMod t) :=
    fun i hi1 hik ↦ by simpa using he i hi1 hik
  by_cases heven : Even (p ^ k)
  · simp only [heven, ↓reduceIte] at hpar
    rcases hpar with ⟨hb, ⟨ha, hc⟩ | ⟨ht_ev, ha, hc⟩⟩
    · let hmod := multigraphRelators_mulEquiv_of_modEq (p := p) (k := k) (t := t) μ
        (a₁ := a) (b₁ := b) (c₁ := c) (a₂ := -1) (b₂ := 0) (c₂ := 0) (e₂ := fun _ ↦ 0)
        (by rw [Int.cast_neg, Int.cast_one]; exact ha)
        (by rw [Int.cast_zero]; exact hb)
        (by rw [Int.cast_zero]; exact hc) he0
      have hiso0 : Nonempty (M.Iso (mapM0 hq heven ht hμ)) := by
        rw [mapM0_def, iso_multigraphCayleyMap_iff hM.1 d₀ hq hμ (isAdmissible_M0 heven ht μ)]
        exact ⟨φ.trans hmod, by simp [hφx, hmod], by simp [hφy, hmod]⟩
      rcases Nat.even_or_odd t with ht_ev | ht_odd
      · exact Or.inr ⟨heven, ht_ev, Or.inl hiso0⟩
      · exact Or.inl ⟨ht_odd, by rwa [mapM2_eq_mapM0_of_even hq heven ht_odd hμ]⟩
    · let hmod := multigraphRelators_mulEquiv_of_modEq (p := p) (k := k) (t := t) μ
        (a₁ := a) (b₁ := b) (c₁ := c) (a₂ := ((t / 2 : ℕ) : ℤ) - 1) (b₂ := 0)
        (c₂ := ((t / 2 : ℕ) : ℤ)) (e₂ := fun _ ↦ 0)
        (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]; exact ha)
        (by rw [Int.cast_zero]; exact hb)
        (by rw [Int.cast_natCast]; exact hc) he0
      have hiso1 : Nonempty (M.Iso (mapM1 hq heven ht_ev ht hμ)) := by
        rw [mapM1_def,
          iso_multigraphCayleyMap_iff hM.1 d₀ hq hμ (isAdmissible_M1 heven ht_ev ht μ)]
        exact ⟨φ.trans hmod, by simp [hφx, hmod], by simp [hφy, hmod]⟩
      exact Or.inr ⟨heven, ht_ev, Or.inr hiso1⟩
  · simp only [heven, ↓reduceIte] at hpar
    rcases hpar with ⟨ht_odd, ha, hb, hc⟩
    have ha' : (a : ZMod t) =
        (((if Even (p ^ k) then (-1 : ℤ)
          else if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1) : ℤ) : ZMod t) := by
      simp only [heven, ↓reduceIte]
      split_ifs with h3
      · rw [Int.cast_natCast]; simpa [h3] using ha
      · rw [Int.cast_neg, Int.cast_one]; simpa [h3] using ha
    have hb' : (b : ZMod t) =
        (((if Even (p ^ k) then (0 : ℤ) else (((p + t) / 2 : ℕ) : ℤ)) : ℤ) : ZMod t) := by
      simp only [heven, ↓reduceIte, Int.cast_natCast]; exact hb
    have hc' : (c : ZMod t) =
        (((if Even (p ^ k) then (0 : ℤ)
          else (coeffLiftSum k μ : ℤ) * (((t + 1) / 2 : ℕ) : ℤ)) : ℤ) : ZMod t) := by
      simp only [heven, ↓reduceIte, Int.cast_mul, Int.cast_natCast]; exact hc
    let hmod := multigraphRelators_mulEquiv_of_modEq (p := p) (k := k) (t := t) μ
      ha' hb' hc' he0
    refine Or.inl ⟨ht_odd, ?_⟩
    rw [mapM2_def, iso_multigraphCayleyMap_iff hM.1 d₀ hq hμ (isAdmissible_M2 ht_odd μ)]
    exact ⟨φ.trans hmod, by simp [hφx, hmod], by simp [hφy, hmod]⟩

end Realization

/-! ### Section 2: Isomorphism Criterion and Theorem 4 -/

section TheoremFour

private lemma multigraph_rel_x_pow_eq_one (p k t : ℕ) (μ : Polynomial (ZMod p))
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

/-- **Isomorphism criterion for admissible Cayley maps**: two admissible `multigraphCayleyMap`s
for the same `(p, k, t)` with $p^k > 4$ are isomorphic if and only if they share the same
primitive polynomial $\mu$ and the same parameter $a \bmod t$. -/
theorem multigraphCayleyMap_iso_iff {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ₁ μ₂ : Polynomial (ZMod p)} (hμ₁ : IsMonicPrimitivePoly p k μ₁)
    (hμ₂ : IsMonicPrimitivePoly p k μ₂) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {e₁ e₂ : ℕ → ℤ}
    (hadm₁ : IsAdmissibleMultigraphParams p k t μ₁ a₁ b₁ c₁ e₁)
    (hadm₂ : IsAdmissibleMultigraphParams p k t μ₂ a₂ b₂ c₂ e₂) :
    Nonempty ((multigraphCayleyMap hq hμ₁ hadm₁).Iso (multigraphCayleyMap hq hμ₂ hadm₂)) ↔
      μ₁ = μ₂ ∧ (a₁ : ZMod t) = a₂ := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  have ht : 1 ≤ t := hadm₁.one_le
  constructor
  · intro hiso
    obtain ⟨ξ₁, hξ₁, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₁
    obtain ⟨ξ₂, hξ₂, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₂
    set μ₁ := minpoly (ZMod p) (ξ₁ : GaloisField p k)
    set μ₂ := minpoly (ZMod p) (ξ₂ : GaloisField p k)
    set M₁ := multigraphCayleyMap hq hμ₁ hadm₁
    set G₁ := PresentedGroup (multigraphRelators p k t μ₁ a₁ b₁ c₁ e₁)
    set G₂ := PresentedGroup (multigraphRelators p k t μ₂ a₂ b₂ c₂ e₂)
    obtain ⟨d₁, φ₁, hφ₁x, hφ₁y, _⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ₁ hadm₁
    have hM₁ := (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ₁ hadm₁).1
    obtain ⟨φ₂, hφ₂x, hφ₂y⟩ :=
      (iso_multigraphCayleyMap_iff hM₁ d₁ hq hμ₂ hadm₂).mp hiso
    let φ : G₁ ≃* G₂ := φ₁.symm.trans φ₂
    have hφ0 : φ (PresentedGroup.of 0) = PresentedGroup.of 0 := by
      change φ₂ (φ₁.symm (PresentedGroup.of 0)) = PresentedGroup.of 0
      rw [← hφ₁x, MulEquiv.symm_apply_apply, hφ₂x]
    have hφ1 : φ (PresentedGroup.of 1) = PresentedGroup.of 1 := by
      change φ₂ (φ₁.symm (PresentedGroup.of 1)) = PresentedGroup.of 1
      rw [← hφ₁y, MulEquiv.symm_apply_apply, hφ₂y]
    set N₁ : Subgroup G₁ := Subgroup.zpowers ((PresentedGroup.of 1 : G₁) ^ (p ^ k - 1))
    set N₂ : Subgroup G₂ := Subgroup.zpowers ((PresentedGroup.of 1 : G₂) ^ (p ^ k - 1))
    have : N₁.Normal :=
      Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ₁ a₁ b₁ c₁ e₁)
    have : N₂.Normal :=
      Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ₂ a₂ b₂ c₂ e₂)
    have hmapN : N₁.map φ.toMonoidHom = N₂ := by
      rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_pow, hφ1]
    let φQ : (G₁ ⧸ N₁) ≃* (G₂ ⧸ N₂) := QuotientGroup.congr N₁ N₂ φ hmapN
    let eQ₁ : (G₁ ⧸ N₁) ≃* TauCeti.AffineGroup (GaloisField p k) :=
      (multigraphQuotientSimpleEquiv (t := t) μ₁ a₁ b₁ c₁ e₁).trans (simplePresEquivAffine hk hξ₁)
    let eQ₂ : (G₂ ⧸ N₂) ≃* TauCeti.AffineGroup (GaloisField p k) :=
      (multigraphQuotientSimpleEquiv (t := t) μ₂ a₂ b₂ c₂ e₂).trans (simplePresEquivAffine hk hξ₂)
    let θ : MulAut (TauCeti.AffineGroup (GaloisField p k)) := (eQ₁.symm.trans φQ).trans eQ₂
    have heQ₁_0 : eQ₁ (QuotientGroup.mk (PresentedGroup.of 0)) = affineU ξ₁ := by
      change simplePresEquivAffine hk hξ₁
        (multigraphQuotientSimpleEquiv (t := t) μ₁ a₁ b₁ c₁ e₁
          (QuotientGroup.mk (PresentedGroup.of 0))) = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero]
    have heQ₁_1 : eQ₁ (QuotientGroup.mk (PresentedGroup.of 1)) = affineV ξ₁ := by
      change simplePresEquivAffine hk hξ₁
        (multigraphQuotientSimpleEquiv (t := t) μ₁ a₁ b₁ c₁ e₁
          (QuotientGroup.mk (PresentedGroup.of 1))) = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
    have heQ₂_0 : eQ₂ (QuotientGroup.mk (PresentedGroup.of 0)) = affineU ξ₂ := by
      change simplePresEquivAffine hk hξ₂
        (multigraphQuotientSimpleEquiv (t := t) μ₂ a₂ b₂ c₂ e₂
          (QuotientGroup.mk (PresentedGroup.of 0))) = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero]
    have heQ₂_1 : eQ₂ (QuotientGroup.mk (PresentedGroup.of 1)) = affineV ξ₂ := by
      change simplePresEquivAffine hk hξ₂
        (multigraphQuotientSimpleEquiv (t := t) μ₂ a₂ b₂ c₂ e₂
          (QuotientGroup.mk (PresentedGroup.of 1))) = _
      rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
    have hμ_eq : μ₁ = μ₂ := (exists_mulAut_affine_iff_minpoly_eq hξ₁ hξ₂).mp ⟨θ, ?_, ?_⟩
    · have hrel1 := congrArg φ (multigraph_rel_x_pow_eq_one p k t μ₁ a₁ b₁ c₁ e₁)
      rw [map_mul, map_pow, map_zpow, hφ0, hφ1, map_one] at hrel1
      have hrel2 := multigraph_rel_x_pow_eq_one p k t μ₂ a₂ b₂ c₂ e₂
      have hpow_eq : (PresentedGroup.of 1 : G₂) ^ ((1 - (p ^ k : ℤ)) * a₁) =
          (PresentedGroup.of 1 : G₂) ^ ((1 - (p ^ k : ℤ)) * a₂) :=
        mul_left_cancel (hrel1.trans hrel2.symm)
      have hdiff : (PresentedGroup.of 1 : G₂) ^ ((1 - (p ^ k : ℤ)) * (a₁ - a₂)) = 1 := by
        rw [mul_sub, zpow_sub, hpow_eq, mul_inv_cancel]
      have hy₂_ord := (thm_Gpt_converse hq hμ₂ hadm₂).2
      have hdvd : (((p ^ k - 1) * t : ℕ) : ℤ) ∣ (1 - (p ^ k : ℤ)) * (a₁ - a₂) := by
        rw [← hy₂_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hdiff
      rw [show (1 - (p ^ k : ℤ)) * (a₁ - a₂) = -(((p ^ k - 1 : ℕ) : ℤ) * (a₁ - a₂)) by
        zify [show 1 ≤ p ^ k by omega]; ring, dvd_neg, Nat.cast_mul] at hdvd
      have htdvd : (t : ℤ) ∣ a₁ - a₂ :=
        (mul_dvd_mul_iff_left (by omega : ((p ^ k - 1 : ℕ) : ℤ) ≠ 0)).mp hdvd
      exact ⟨hμ_eq, ((ZMod.intCast_eq_intCast_iff_dvd_sub a₂ a₁ t).mpr htdvd).symm⟩
    · change eQ₂ (φQ (eQ₁.symm (affineU ξ₁))) = affineU ξ₂
      rw [← heQ₁_0, MulEquiv.symm_apply_apply]
      change eQ₂ (QuotientGroup.mk (φ (PresentedGroup.of 0))) = affineU ξ₂
      rw [hφ0, heQ₂_0]
    · change eQ₂ (φQ (eQ₁.symm (affineV ξ₁))) = affineV ξ₂
      rw [← heQ₁_1, MulEquiv.symm_apply_apply]
      change eQ₂ (QuotientGroup.mk (φ (PresentedGroup.of 1))) = affineV ξ₂
      rw [hφ1, heQ₂_1]
  · rintro ⟨rfl, ha⟩
    rcases (isAdmissibleMultigraphParams_iff p k t μ₁ a₁ b₁ c₁ e₁).mp hadm₁ with ⟨_, he₁, hpar₁⟩
    rcases (isAdmissibleMultigraphParams_iff p k t μ₁ a₂ b₂ c₂ e₂).mp hadm₂ with ⟨_, he₂, hpar₂⟩
    have he : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e₁ i : ZMod t) = e₂ i := fun i hi1 hik ↦ by
      rw [he₁ i hi1 hik, he₂ i hi1 hik]
    have hbc : (b₁ : ZMod t) = b₂ ∧ (c₁ : ZMod t) = c₂ := by
      by_cases heven : Even (p ^ k)
      · simp only [heven, ↓reduceIte] at hpar₁ hpar₂
        refine ⟨hpar₁.1.trans hpar₂.1.symm, ?_⟩
        rcases hpar₁.2 with ⟨ha₁, hc₁⟩ | ⟨ht_ev, ha₁, hc₁⟩ <;>
          rcases hpar₂.2 with ⟨ha₂, hc₂⟩ | ⟨ht_ev', ha₂, hc₂⟩
        · exact hc₁.trans hc₂.symm
        · exact absurd (ha₁.symm.trans (ha.trans ha₂)) (neg_one_ne_half_sub_one_zmod ht_ev' ht)
        · exact absurd (ha₂.symm.trans (ha.symm.trans ha₁))
            (neg_one_ne_half_sub_one_zmod ht_ev ht)
        · exact hc₁.trans hc₂.symm
      · simp only [heven, ↓reduceIte] at hpar₁ hpar₂
        exact ⟨hpar₁.2.2.1.trans hpar₂.2.2.1.symm, hpar₁.2.2.2.trans hpar₂.2.2.2.symm⟩
    obtain ⟨d₁, φ₁, hφ₁x, hφ₁y, _⟩ := exists_autMulEquiv_multigraphCayleyMap hq hμ₁ hadm₁
    have hM₁ := (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ₁ hadm₁).1
    let hmod := multigraphRelators_mulEquiv_of_modEq (p := p) (k := k) (t := t) μ₁
      ha hbc.1 hbc.2 he
    exact (iso_multigraphCayleyMap_iff hM₁ d₁ hq hμ₂ hadm₂).mpr
      ⟨φ₁.trans hmod, by simp [hφ₁x, hmod], by simp [hφ₁y, hmod]⟩

/-- For even $q = 2^k > 4$ and even $t \ge 2$, the two canonical embeddings
$\mathcal{M}_0(q, t; \mu)$ and $\mathcal{M}_1(q, t; \mu)$ are never isomorphic. -/
theorem mapM0_not_iso_mapM1 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht_ev : Even t) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    ¬ Nonempty ((mapM0 hq heven ht hμ).Iso (mapM1 hq heven ht_ev ht hμ)) := by
  rw [mapM0_def, mapM1_def, multigraphCayleyMap_iso_iff]
  rintro ⟨_, ha⟩
  rw [Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ha
  exact neg_one_ne_half_sub_one_zmod ht_ev ht ha

/-- An admissible triple $(p, k, t; \mu)$ in the indexing set $S$ of Theorem 4, with prime power
$q = p^k > 4$, multiplicity $t \ge 1$ (odd whenever $q$ is odd), and monic primitive polynomial
$\mu \in \mathbb{F}_p[X]$ of degree $k$. -/
structure AdmissibleTriple where
  /-- Prime base $p$ of the prime power $q = p^k$. -/
  p : ℕ
  /-- Primality of $p$. -/
  hp : p.Prime
  /-- Exponent $k$ of the prime power $q = p^k$. -/
  k : ℕ
  /-- Strict lower bound $p^k > 4$. -/
  hq : 4 < p ^ k
  /-- Edge multiplicity $t$. -/
  t : ℕ
  /-- Positivity of the multiplicity $t \ge 1$. -/
  ht : 1 ≤ t
  /-- Parity admissibility: odd $p^k$ forces odd $t$. -/
  hodd : ¬ Even (p ^ k) → Odd t
  /-- Monic primitive polynomial $\mu \in \mathbb{F}_p[X]$ of degree $k$. -/
  μ : Polynomial (ZMod p)
  /-- Proof that $\mu$ is monic primitive of degree $k$. -/
  hμ : @IsMonicPrimitivePoly p k ⟨hp⟩ μ

/-- Canonical index for the pairwise non-isomorphic family of orientably-regular $K_q^{(t)}$-maps
($q = p^k > 4$) in Theorem 4: `m0` and `m1` index $\mathcal{M}_0(q, t; \mu)$
and $\mathcal{M}_1(q, t; \mu)$ when both $q$ and $t$ are even, and `m2` indexes
$\mathcal{M}_2(q, t; \mu)$ when $t$ is odd. -/
inductive CanonicalMapIndex where
  /-- Index for $\mathcal{M}_0(q, t; \mu)$ with even $q = 2^k > 4$ and even $t \ge 2$. -/
  | m0 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k)) (ht_ev : Even s.t)
  /-- Index for $\mathcal{M}_1(q, t; \mu)$ with even $q = 2^k > 4$ and even $t \ge 2$. -/
  | m1 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k)) (ht_ev : Even s.t)
  /-- Index for $\mathcal{M}_2(q, t; \mu)$ with $q = p^k > 4$ and odd $t \ge 1$. -/
  | m2 (s : AdmissibleTriple) (ht_odd : Odd s.t)

/-- Underlying admissible triple of a `CanonicalMapIndex`. -/
def CanonicalMapIndex.triple : CanonicalMapIndex → AdmissibleTriple
  | .m0 s _ _ => s
  | .m1 s _ _ => s
  | .m2 s _ => s

/-- `triple` on the `m0` constructor returns the underlying `AdmissibleTriple`. -/
@[simp]
theorem CanonicalMapIndex.triple_m0 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k))
    (ht_ev : Even s.t) : (CanonicalMapIndex.m0 s heven ht_ev).triple = s := by rfl

/-- `triple` on the `m1` constructor returns the underlying `AdmissibleTriple`. -/
@[simp]
theorem CanonicalMapIndex.triple_m1 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k))
    (ht_ev : Even s.t) : (CanonicalMapIndex.m1 s heven ht_ev).triple = s := by rfl

/-- `triple` on the `m2` constructor returns the underlying `AdmissibleTriple`. -/
@[simp]
theorem CanonicalMapIndex.triple_m2 (s : AdmissibleTriple) (ht_odd : Odd s.t) :
    (CanonicalMapIndex.m2 s ht_odd).triple = s := by rfl

/-- The canonical orientably-regular $K_q^{(t)}$-map attached to `idx : CanonicalMapIndex`. -/
noncomputable def canonicalMap : CanonicalMapIndex → PaperLib.RibbonGraph.{0}
  | .m0 s heven _ => @mapM0 s.p s.k s.t ⟨s.hp⟩ s.hq heven s.ht s.μ s.hμ
  | .m1 s heven ht_ev => @mapM1 s.p s.k s.t ⟨s.hp⟩ s.hq heven ht_ev s.ht s.μ s.hμ
  | .m2 s ht_odd => @mapM2 s.p s.k s.t ⟨s.hp⟩ s.hq ht_odd s.μ s.hμ

/-- Evaluating `canonicalMap` on an `m0` index yields `mapM0`. -/
@[simp]
theorem canonicalMap_m0 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k)) (ht_ev : Even s.t) :
    canonicalMap (.m0 s heven ht_ev) =
      @mapM0 s.p s.k s.t ⟨s.hp⟩ s.hq heven s.ht s.μ s.hμ := by rfl

/-- Evaluating `canonicalMap` on an `m1` index yields `mapM1`. -/
@[simp]
theorem canonicalMap_m1 (s : AdmissibleTriple) (heven : Even (s.p ^ s.k)) (ht_ev : Even s.t) :
    canonicalMap (.m1 s heven ht_ev) =
      @mapM1 s.p s.k s.t ⟨s.hp⟩ s.hq heven ht_ev s.ht s.μ s.hμ := by rfl

/-- Evaluating `canonicalMap` on an `m2` index yields `mapM2`. -/
@[simp]
theorem canonicalMap_m2 (s : AdmissibleTriple) (ht_odd : Odd s.t) :
    canonicalMap (.m2 s ht_odd) = @mapM2 s.p s.k s.t ⟨s.hp⟩ s.hq ht_odd s.μ s.hμ := by rfl

/-- Every map `canonicalMap idx` is an orientably-regular embedding of
$K_{p^k}^{(t)}$ for `(p, k, t)` from `idx.triple`. -/
theorem isOrientablyRegularCompleteMultigraph_canonicalMap (idx : CanonicalMapIndex) :
    IsOrientablyRegularCompleteMultigraph (canonicalMap idx)
      (idx.triple.p ^ idx.triple.k) idx.triple.t := by
  cases idx with
  | m0 s heven ht_ev =>
    exact @isOrientablyRegularCompleteMultigraph_mapM0 s.p s.k s.t ⟨s.hp⟩ s.hq heven s.ht s.μ s.hμ
  | m1 s heven ht_ev =>
    exact @isOrientablyRegularCompleteMultigraph_mapM1 s.p s.k s.t ⟨s.hp⟩ s.hq heven ht_ev s.ht
      s.μ s.hμ
  | m2 s ht_odd =>
    exact @isOrientablyRegularCompleteMultigraph_mapM2 s.p s.k s.t ⟨s.hp⟩ s.hq ht_odd s.μ s.hμ

private lemma params_eq_of_canonicalMap_iso {idx₁ idx₂ : CanonicalMapIndex}
    (hiso : Nonempty ((canonicalMap idx₁).Iso (canonicalMap idx₂))) :
    idx₁.triple.p = idx₂.triple.p ∧ idx₁.triple.k = idx₂.triple.k ∧
      idx₁.triple.t = idx₂.triple.t := by
  obtain ⟨f⟩ := hiso
  have hM₁ := isOrientablyRegularCompleteMultigraph_canonicalMap idx₁
  have hM₂ := isOrientablyRegularCompleteMultigraph_canonicalMap idx₂
  have hq_eq : idx₁.triple.p ^ idx₁.triple.k = idx₂.triple.p ^ idx₂.triple.k :=
    hM₁.2.1.symm.trans (f.vertexCount_eq.trans hM₂.2.1)
  have hpk := primePow_eq_imp idx₁.triple.hp idx₂.triple.hp
    (one_le_k_of_four_lt idx₁.triple.hq) hq_eq
  have haut : Nat.card (canonicalMap idx₁).Aut = Nat.card (canonicalMap idx₂).Aut :=
    Nat.card_congr (isoAutMulEquiv f).toEquiv
  rw [card_aut_eq_of_completeMultigraph hM₁, card_aut_eq_of_completeMultigraph hM₂, hq_eq] at haut
  have hq2 := idx₂.triple.hq
  have ht_eq : idx₁.triple.t = idx₂.triple.t :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) haut
  exact ⟨hpk.1, hpk.2, ht_eq⟩

/-- **Theorem 4 (`\label{thm:iso}`, pairwise non-isomorphism)**: among all canonical maps
$\mathcal{M}_i(q, t; \mu)$ indexed by `CanonicalMapIndex`, no two distinct indices yield
isomorphic maps. -/
theorem thm_iso_nonisomorphic (idx₁ idx₂ : CanonicalMapIndex) :
    Nonempty ((canonicalMap idx₁).Iso (canonicalMap idx₂)) ↔ idx₁ = idx₂ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ h ▸ ⟨RibbonGraph.Iso.refl _⟩⟩
  obtain ⟨hp_eq, hk_eq, ht_eq⟩ := params_eq_of_canonicalMap_iso hiso
  rcases idx₁ with
    ⟨⟨p₁, hp₁, k₁, hq₁, t₁, ht₁, hodd₁, μ₁, hμ₁⟩, hev₁, htev₁⟩ |
    ⟨⟨p₁, hp₁, k₁, hq₁, t₁, ht₁, hodd₁, μ₁, hμ₁⟩, hev₁, htev₁⟩ |
    ⟨⟨p₁, hp₁, k₁, hq₁, t₁, ht₁, hodd₁, μ₁, hμ₁⟩, htodd₁⟩ <;>
  rcases idx₂ with
    ⟨⟨p₂, hp₂, k₂, hq₂, t₂, ht₂, hodd₂, μ₂, hμ₂⟩, hev₂, htev₂⟩ |
    ⟨⟨p₂, hp₂, k₂, hq₂, t₂, ht₂, hodd₂, μ₂, hμ₂⟩, hev₂, htev₂⟩ |
    ⟨⟨p₂, hp₂, k₂, hq₂, t₂, ht₂, hodd₂, μ₂, hμ₂⟩, htodd₂⟩ <;>
  simp only [CanonicalMapIndex.triple_m0, CanonicalMapIndex.triple_m1,
    CanonicalMapIndex.triple_m2] at hp_eq hk_eq ht_eq <;>
  (subst hp_eq; subst hk_eq; subst ht_eq;
    have : Fact p₁.Prime := ⟨hp₁⟩;
    simp only [canonicalMap_m0, canonicalMap_m1, canonicalMap_m2] at hiso)
  · rw [mapM0_def, mapM0_def, multigraphCayleyMap_iso_iff] at hiso
    rcases hiso with ⟨rfl, _⟩; rfl
  · rw [mapM0_def, mapM1_def, multigraphCayleyMap_iso_iff] at hiso
    have ha := hiso.2
    rw [Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ha
    exact absurd ha (neg_one_ne_half_sub_one_zmod htev₁ ht₁)
  · exact absurd htev₁ (Nat.not_even_iff_odd.mpr htodd₂)
  · rw [mapM1_def, mapM0_def, multigraphCayleyMap_iso_iff] at hiso
    have ha := hiso.2.symm
    rw [Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ha
    exact absurd ha (neg_one_ne_half_sub_one_zmod htev₁ ht₁)
  · rw [mapM1_def, mapM1_def, multigraphCayleyMap_iso_iff] at hiso
    rcases hiso with ⟨rfl, _⟩; rfl
  · exact absurd htev₁ (Nat.not_even_iff_odd.mpr htodd₂)
  · exact absurd htev₂ (Nat.not_even_iff_odd.mpr htodd₁)
  · exact absurd htev₂ (Nat.not_even_iff_odd.mpr htodd₁)
  · rw [mapM2_def, mapM2_def, multigraphCayleyMap_iso_iff] at hiso
    rcases hiso with ⟨rfl, _⟩; rfl

/-- Every orientably-regular embedding of $K_{p^k}^{(t)}$ ($p^k > 4$, $t \ge 1$) is isomorphic to
`canonicalMap idx` for a unique `idx : CanonicalMapIndex`. -/
theorem existsUnique_canonicalMap_iso {M : PaperLib.RibbonGraph.{0}} {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : 1 ≤ t) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) t) :
    ∃! idx : CanonicalMapIndex, Nonempty (M.Iso (canonicalMap idx)) := by
  have hodd : ¬ Even (p ^ k) → Odd t := fun hne ↦ odd_t_of_odd_primePow_of_four_lt hq hne ht hM
  obtain ⟨μ, hμ, ⟨ht_odd, hiso⟩ | ⟨heven, ht_ev, hiso | hiso⟩⟩ :=
    multigraph_exists_iso_canonical hq ht hM
  · let s : AdmissibleTriple := ⟨p, Fact.out, k, hq, t, ht, hodd, μ, hμ⟩
    refine ⟨.m2 s ht_odd, hiso, fun idx hidx ↦ ?_⟩
    obtain ⟨f₁⟩ := hidx; obtain ⟨f₂⟩ := hiso
    exact (thm_iso_nonisomorphic idx (.m2 s ht_odd)).mp ⟨f₁.symm.trans f₂⟩
  · let s : AdmissibleTriple := ⟨p, Fact.out, k, hq, t, ht, hodd, μ, hμ⟩
    refine ⟨.m0 s heven ht_ev, hiso, fun idx hidx ↦ ?_⟩
    obtain ⟨f₁⟩ := hidx; obtain ⟨f₂⟩ := hiso
    exact (thm_iso_nonisomorphic idx (.m0 s heven ht_ev)).mp ⟨f₁.symm.trans f₂⟩
  · let s : AdmissibleTriple := ⟨p, Fact.out, k, hq, t, ht, hodd, μ, hμ⟩
    refine ⟨.m1 s heven ht_ev, hiso, fun idx hidx ↦ ?_⟩
    obtain ⟨f₁⟩ := hidx; obtain ⟨f₂⟩ := hiso
    exact (thm_iso_nonisomorphic idx (.m1 s heven ht_ev)).mp ⟨f₁.symm.trans f₂⟩

/-- **Theorem 4 (`\label{thm:iso}`, exact enumeration for $q = p^k > 4$)**: the number of pairwise
non-isomorphic orientably-regular embeddings of $K_{p^k}^{(t)}$ equals $\varphi(p^k - 1)/k$ if $t$
is odd, $2\varphi(p^k - 1)/k$ if both $p^k$ and $t$ are even, and $0$ if $p^k$ is odd and $t$ is
even. -/
theorem card_completeMultigraphMapClass_of_four_lt (p k t : ℕ) [Fact p.Prime]
    (hq : 4 < p ^ k) (ht : 1 ≤ t) :
    Nat.card (CompleteMultigraphMapClass (p ^ k) t) =
      if Odd t then Nat.totient (p ^ k - 1) / k
      else if Even (p ^ k) then 2 * (Nat.totient (p ^ k - 1) / k)
      else 0 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  let P := { μ : Polynomial (ZMod p) // IsMonicPrimitivePoly p k μ }
  by_cases ht_odd : Odd t
  · simp only [ht_odd, ↓reduceIte]
    let f : P → CompleteMultigraphMapClass (p ^ k) t := fun ⟨_, hμ⟩ ↦
      Quotient.mk (CompleteMapSetoid (p ^ k) t)
        ⟨mapM2 hq ht_odd hμ, isOrientablyRegularCompleteMultigraph_mapM2 hq ht_odd hμ⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ heq ↦ ?_, fun q ↦ ?_⟩
      · have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
        dsimp only at hiso
        rw [mapM2_def, mapM2_def, multigraphCayleyMap_iso_iff] at hiso
        exact Subtype.ext hiso.1
      · obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨μ, hμ, ⟨_, ⟨isoM⟩⟩ | ⟨_, ht_ev, _⟩⟩ := multigraph_exists_iso_canonical hq ht hM
        · exact ⟨⟨μ, hμ⟩, (completeMultigraphMapClass_eq_iff _ _).mpr ⟨isoM.symm⟩⟩
        · exact absurd ht_ev (Nat.not_even_iff_odd.mpr ht_odd)
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), card_isMonicPrimitivePoly p k hk]
  · simp only [ht_odd, ↓reduceIte]
    have ht_ev : Even t := Nat.not_odd_iff_even.mp ht_odd
    by_cases heven : Even (p ^ k)
    · simp only [heven, ↓reduceIte]
      let f : Bool × P → CompleteMultigraphMapClass (p ^ k) t := fun
        | (false, ⟨_, hμ⟩) => Quotient.mk (CompleteMapSetoid (p ^ k) t)
            ⟨mapM0 hq heven ht hμ, isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ⟩
        | (true, ⟨_, hμ⟩) => Quotient.mk (CompleteMapSetoid (p ^ k) t)
            ⟨mapM1 hq heven ht_ev ht hμ,
              isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun ⟨b₁, ⟨μ₁, hμ₁⟩⟩ ⟨b₂, ⟨μ₂, hμ₂⟩⟩ heq ↦ ?_, fun q ↦ ?_⟩
        · cases b₁ <;> cases b₂
          · have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
            dsimp only at hiso
            rw [mapM0_def, mapM0_def, multigraphCayleyMap_iso_iff] at hiso
            exact Prod.ext rfl (Subtype.ext hiso.1)
          · have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
            dsimp only at hiso
            rw [mapM0_def, mapM1_def, multigraphCayleyMap_iso_iff] at hiso
            have ha := hiso.2
            rw [Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ha
            exact absurd ha (neg_one_ne_half_sub_one_zmod ht_ev ht)
          · have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
            dsimp only at hiso
            rw [mapM1_def, mapM0_def, multigraphCayleyMap_iso_iff] at hiso
            have ha := hiso.2.symm
            rw [Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ha
            exact absurd ha (neg_one_ne_half_sub_one_zmod ht_ev ht)
          · have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
            dsimp only at hiso
            rw [mapM1_def, mapM1_def, multigraphCayleyMap_iso_iff] at hiso
            exact Prod.ext rfl (Subtype.ext hiso.1)
        · obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
          obtain ⟨μ, hμ, hcase⟩ := multigraph_exists_iso_canonical hq ht hM
          rcases hcase with ⟨ht_o, _⟩ | ⟨_, _, h01⟩
          · exact absurd ht_o ht_odd
          · rcases h01 with h0 | h1
            · obtain ⟨isoM⟩ := h0
              exact ⟨(false, ⟨μ, hμ⟩), (completeMultigraphMapClass_eq_iff _ _).mpr ⟨isoM.symm⟩⟩
            · obtain ⟨isoM⟩ := h1
              exact ⟨(true, ⟨μ, hμ⟩), (completeMultigraphMapClass_eq_iff _ _).mpr ⟨isoM.symm⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_eq_fintype_card,
        Fintype.card_bool, card_isMonicPrimitivePoly p k hk]
    · simp only [heven, ↓reduceIte]
      have hempty : IsEmpty (CompleteMultigraphMapClass (p ^ k) t) := ⟨fun q ↦ by
        obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
        exact ht_odd (odd_t_of_odd_primePow_of_four_lt hq heven ht hM)⟩
      exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Theorem 4**: combined statement asserting pairwise non-isomorphism
across the entire canonical family `CanonicalMapIndex` and the exact enumeration of isomorphism
classes for every prime power $q = p^k > 4$ and $t \ge 1$. -/
theorem thm_iso :
    (∀ idx₁ idx₂ : CanonicalMapIndex,
      Nonempty ((canonicalMap idx₁).Iso (canonicalMap idx₂)) ↔ idx₁ = idx₂) ∧
    (∀ (p k t : ℕ) [Fact p.Prime], 4 < p ^ k → 1 ≤ t →
      Nat.card (CompleteMultigraphMapClass (p ^ k) t) =
        if Odd t then Nat.totient (p ^ k - 1) / k
        else if Even (p ^ k) then 2 * (Nat.totient (p ^ k - 1) / k)
        else 0) :=
  ⟨thm_iso_nonisomorphic, fun p k t _ hq ht ↦
    card_completeMultigraphMapClass_of_four_lt p k t hq ht⟩

end TheoremFour

/-! ### Section 3: Theorem 1 -/

section TheoremOne

/-- **Theorem 1 (`\label{thm:intro}`, existence)**: for $r \ge 5$ and $t \ge 1$, the complete
multigraph $K_r^{(t)}$ admits an orientably-regular embedding if and only if $r$ is a prime power
and $t$ is odd whenever $r$ is odd. -/
theorem thm_intro_exists {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t) :
    (∃ M : PaperLib.RibbonGraph.{0}, IsOrientablyRegularCompleteMultigraph M r t) ↔
      (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ r = p ^ k) ∧ (Odd r → Odd t) := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      primePow_of_orientablyRegularCompleteMultigraph (by omega) ht hM
    refine ⟨⟨p, k, hp, hk, rfl⟩, fun hodd ↦ ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    exact odd_t_of_odd_primePow_of_four_lt (by omega) (Nat.not_even_iff_odd.mpr hodd) ht hM
  · rintro ⟨⟨p, k, hp, hk, rfl⟩, hpar⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨μ, hμ⟩ := exists_isMonicPrimitivePoly p k hk
    rcases Nat.even_or_odd t with ht_ev | ht_odd
    · have heven : Even (p ^ k) := by
        by_contra hne
        exact (Nat.not_even_iff_odd.mpr (hpar (Nat.not_even_iff_odd.mp hne))) ht_ev
      exact ⟨mapM0 (by omega) heven ht hμ,
        isOrientablyRegularCompleteMultigraph_mapM0 (by omega) heven ht hμ⟩
    · exact ⟨mapM2 (by omega) ht_odd hμ,
        isOrientablyRegularCompleteMultigraph_mapM2 (by omega) ht_odd hμ⟩

/-- **Theorem 1 (`\label{thm:intro}`, enumeration)**: for a prime power $r = p^k \ge 5$ and
$t \ge 1$, the number of pairwise non-isomorphic orientably-regular embeddings of $K_{p^k}^{(t)}$
is $\varphi(p^k - 1)/k$ if $t$ is odd, and $2\varphi(p^k - 1)/k$ if both $t$ and $p^k$ are
even. -/
theorem thm_intro_card {p k t : ℕ} [Fact p.Prime] (hr : 5 ≤ p ^ k) (ht : 1 ≤ t) :
    (Odd t → Nat.card (CompleteMultigraphMapClass (p ^ k) t) = Nat.totient (p ^ k - 1) / k) ∧
    (Even t → Even (p ^ k) →
      Nat.card (CompleteMultigraphMapClass (p ^ k) t) = 2 * (Nat.totient (p ^ k - 1) / k)) := by
  have hcard := card_completeMultigraphMapClass_of_four_lt p k t (by omega) ht
  refine ⟨fun ht_odd ↦ by simpa [ht_odd] using hcard, fun ht_ev heven ↦ ?_⟩
  have hnot_odd : ¬ Odd t := Nat.not_odd_iff_even.mpr ht_ev
  simpa [hnot_odd, heven] using hcard

/-- **Theorem 1**: complete existence and enumeration theorem for
orientably-regular embeddings of complete multigraphs $K_r^{(t)}$ with $r \ge 5$ and $t \ge 1$. -/
theorem thm_intro {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t) :
    ((∃ M : PaperLib.RibbonGraph.{0}, IsOrientablyRegularCompleteMultigraph M r t) ↔
      (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ r = p ^ k) ∧ (Odd r → Odd t)) ∧
    ∀ (p k : ℕ), p.Prime → 1 ≤ k → r = p ^ k →
      (Odd t → Nat.card (CompleteMultigraphMapClass r t) = Nat.totient (r - 1) / k) ∧
      (Even t → Even r →
        Nat.card (CompleteMultigraphMapClass r t) = 2 * (Nat.totient (r - 1) / k)) :=
  ⟨thm_intro_exists hr ht, fun p k hp _ hpk ↦ by
    subst hpk
    have : Fact p.Prime := ⟨hp⟩
    exact thm_intro_card hr ht⟩

end TheoremOne

/-! ### Section 4: Concrete Intended-Domain Witnesses -/

section Witnesses

private lemma zmod2_cube_add_id_add_one_ne_zero (x : ZMod 2) : x ^ 3 + x + 1 ≠ 0 := by
  fin_cases x <;> decide

private lemma isMonicPrimitivePoly_two_three :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsMonicPrimitivePoly 2 3 (Polynomial.X ^ 3 + Polynomial.X + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set μ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hmon : μ.Monic := by
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
        (Polynomial.X ^ 3 : Polynomial (ZMod 2)).degree := by
      compute_degree!
    simpa [μ, add_assoc] using (Polynomial.monic_X_pow 3).add_of_left hlt
  have hdeg : μ.natDegree = 3 := by
    rw [show μ = Polynomial.X ^ 3 + (Polynomial.X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!),
      Polynomial.natDegree_X_pow]
  have hne0 : μ ≠ 0 := hmon.ne_zero
  have heval_ne : ∀ x : ZMod 2, μ.eval x ≠ 0 := fun x ↦ by
    simpa [μ] using zmod2_cube_add_id_add_one_ne_zero x
  have hirr : Irreducible μ := by
    refine ⟨fun hu ↦ by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    by_contra h
    push Not at h
    have ha0 : a ≠ 0 := fun ha ↦ hne0 (by rw [hab, ha, zero_mul])
    have hb0 : b ≠ 0 := fun hb ↦ hne0 (by rw [hab, hb, mul_zero])
    have hdeg_add : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have ha1 : 1 ≤ a.natDegree := by
      by_contra hlt
      exact h.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (by omega : a.natDegree = 0)))
    have hb1 : 1 ≤ b.natDegree := by
      by_contra hlt
      exact h.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (by omega : b.natDegree = 0)))
    have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
    have exists_root_of_deg_one : ∀ f : Polynomial (ZMod 2), f.natDegree = 1 →
        ∃ r : ZMod 2, f.eval r = 0 := fun f hf ↦ by
      refine ⟨-(f.coeff 0) * (f.coeff 1)⁻¹, ?_⟩
      rw [Polynomial.eval_eq_sum_range, hf, Finset.sum_range_succ, Finset.sum_range_one]
      have hc1 : f.coeff 1 ≠ 0 := by
        rw [← hf]
        exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0] at hf; simp at hf)
      simp only [pow_zero, mul_one, pow_one]
      rw [mul_comm (f.coeff 1), mul_assoc, inv_mul_cancel₀ hc1, mul_one, add_neg_cancel]
    rcases hlin with ha_eq | hb_eq
    · obtain ⟨r, hr⟩ := exists_root_of_deg_one a ha_eq
      exact heval_ne r (by rw [hab, Polynomial.eval_mul, hr, zero_mul])
    · obtain ⟨r, hr⟩ := exists_root_of_deg_one b hb_eq
      exact heval_ne r (by rw [hab, Polynomial.eval_mul, hr, mul_zero])
  have : Fact (Irreducible μ) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot μ) = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have _ : Finite (AdjoinRoot μ) := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  have hcard : Nat.card (AdjoinRoot μ) = 2 ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]
  let e : AdjoinRoot μ ≃ₐ[ZMod 2] GaloisField 2 3 := GaloisField.algEquivGaloisField 2 3 hcard
  set α : GaloisField 2 3 := e (AdjoinRoot.root μ)
  have hα_root : Polynomial.aeval α μ = 0 := by
    change Polynomial.aeval (e.toAlgHom (AdjoinRoot.root μ)) μ = 0
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0] at hα_root
    simp [μ] at hα_root
  have hα1 : α ≠ 1 := fun h1 ↦ by
    rw [h1] at hα_root
    have h3 : (1 : GaloisField 2 3) + 1 + 1 = 0 := by simpa [μ] using hα_root
    have h2 : (1 : GaloisField 2 3) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h2, zero_add] at h3
    exact one_ne_zero h3
  let ξ : (GaloisField 2 3)ˣ := Units.mk0 α hα0
  have hξ_ne1 : ξ ≠ 1 := fun h1 ↦ hα1 (congrArg Units.val h1)
  have hcardU : Nat.card (GaloisField 2 3)ˣ = 7 := by
    rw [Nat.card_units, GaloisField.card 2 3 (by decide)]; decide
  have hdvd : orderOf ξ ∣ 7 := by
    rw [← hcardU]; exact orderOf_dvd_natCard ξ
  have hξ : orderOf ξ = 2 ^ 3 - 1 := by
    rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd (orderOf ξ) hdvd with h1 | h7
    · exact absurd (orderOf_eq_one_iff.mp h1) hξ_ne1
    · exact h7
  have hmin : minpoly (ZMod 2) (ξ : GaloisField 2 3) = μ :=
    (minpoly.eq_of_irreducible_of_monic hirr hα_root hmon).symm
  change IsMonicPrimitivePoly 2 3 μ
  rw [← hmin]
  exact isMonicPrimitivePoly_minpoly (p := 2) (k := 3) (by decide) hξ

/-- **Concrete witness for $K_5^{(3)}$**: `mapM2` at $p = 5$, $k = 1$, $t = 3$, $\mu = X + 2$
realizes an orientably-regular embedding of $K_5^{(3)}$ of Schläfli type $\{12, 12\}$ and genus
$11$, and there are exactly $2$ pairwise non-isomorphic orientably-regular embeddings of
$K_5^{(3)}$. -/
theorem witness_K5_3 :
    (∃ M : PaperLib.RibbonGraph.{0},
      IsOrientablyRegularCompleteMultigraph M 5 3 ∧ SchlafliType M 12 12 ∧ M.genus = 11) ∧
    Nat.card (CompleteMultigraphMapClass 5 3) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hμ : IsMonicPrimitivePoly 5 1 (Polynomial.X + Polynomial.C 2) := erratum_thm_Gpt_odd_c.1
  let M := mapM2 (p := 5) (k := 1) (t := 3) (by decide) (by decide) hμ
  have hreg : IsOrientablyRegularCompleteMultigraph M 5 3 :=
    isOrientablyRegularCompleteMultigraph_mapM2 (p := 5) (k := 1) (t := 3) (by decide)
      (by decide) hμ
  have htab := table1_row4 (p := 5) (k := 1) (t := 3) (by decide) (by decide) (by decide) hμ
  have hcard := card_completeMultigraphMapClass_of_four_lt 5 1 3 (by decide) (by decide)
  have htot : Nat.totient 4 = 2 := by decide
  refine ⟨⟨M, hreg, htab.1, htab.2.1⟩, ?_⟩
  simpa [show Odd 3 by decide, htot] using hcard

/-- **Concrete witness pair for $K_8^{(2)}$**: `mapM0` and `mapM1` at $p = 2$, $k = 3$, $t = 2$,
$\mu = X^3 + X + 1$ realize two non-isomorphic orientably-regular embeddings of $K_8^{(2)}$,
having Schläfli types $\{14, 14\}$ (genus $21$) and $\{7, 14\}$ (genus $17$) respectively, and
there are exactly $4$ pairwise non-isomorphic orientably-regular embeddings of $K_8^{(2)}$. -/
theorem witness_K8_2 :
    (∃ M₀ M₁ : PaperLib.RibbonGraph.{0},
      IsOrientablyRegularCompleteMultigraph M₀ 8 2 ∧
      IsOrientablyRegularCompleteMultigraph M₁ 8 2 ∧
      ¬ Nonempty (M₀.Iso M₁) ∧
      SchlafliType M₀ 14 14 ∧ M₀.genus = 21 ∧
      SchlafliType M₁ 7 14 ∧ M₁.genus = 17) ∧
    Nat.card (CompleteMultigraphMapClass 8 2) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hμ : IsMonicPrimitivePoly 2 3 (Polynomial.X ^ 3 + Polynomial.X + 1) :=
    isMonicPrimitivePoly_two_three
  have hq : 4 < 2 ^ 3 := by decide
  have heven : Even (2 ^ 3) := by decide
  have ht_ev : Even 2 := by decide
  have ht : 1 ≤ 2 := by decide
  let M₀ := mapM0 hq heven ht hμ
  let M₁ := mapM1 hq heven ht_ev ht hμ
  have hreg₀ : IsOrientablyRegularCompleteMultigraph M₀ 8 2 :=
    isOrientablyRegularCompleteMultigraph_mapM0 hq heven ht hμ
  have hreg₁ : IsOrientablyRegularCompleteMultigraph M₁ 8 2 :=
    isOrientablyRegularCompleteMultigraph_mapM1 hq heven ht_ev ht hμ
  have hnot_iso : ¬ Nonempty (M₀.Iso M₁) := mapM0_not_iso_mapM1 hq heven ht_ev ht hμ
  have htab₀ := table1_row1 hq heven ht hμ
  have htab₁ := table1_row3 hq heven (by decide : 2 % 4 = 2) hμ
  have hcard := card_completeMultigraphMapClass_of_four_lt 2 3 2 hq ht
  have htot : Nat.totient 7 = 6 := by decide
  have hev8 : Even 8 := by decide
  refine ⟨⟨M₀, M₁, hreg₀, hreg₁, hnot_iso, htab₀.1, htab₀.2.1, htab₁.1, htab₁.2.1⟩, ?_⟩
  simpa [show ¬ Odd 2 by decide, hev8, htot] using hcard

end Witnesses

end Papers.arxiv_2311_09666
