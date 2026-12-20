import Conjectures.TwinPrimes.FqsawinSs2022TwinPrimes

/-!
# Uniform relative errors for translations over large finite fields

This extension uses the public 51-percent odd-characteristic estimate
by zcxiaobao and the characteristic-two theorem by wcwishson in
CGandGameEngineLearner/goldbach-proofs (Apache-2.0). The product comparison,
the uniform removal of weights and the final normalization are exposed here
so that the order of the quantifiers is explicit. Counts and singular
series use the upstream definitions TwinWindow.total and TwinWindow.singular.
-/

noncomputable section
namespace SSTwin
open Polynomial
open scoped Classical

def sing (K : Type) [Field K] [Fintype K] (h : K[X]) : ℝ :=
  ∏' P : K[X], if P.Monic ∧ Irreducible P then
    (if P ∣ h then ((Fintype.card K:ℝ) ^ P.natDegree) / ((Fintype.card K:ℝ) ^ P.natDegree - 1)
    else 1 - 1 / ((Fintype.card K:ℝ) ^ P.natDegree - 1)^2) else 1

open ChowlaAndTwinPrimeOverFqT in
lemma sing_eq {K : Type} [Field K] [Fintype K] (h : K[X]) : sing K h = 𝔖_q h := by
  let f := fun P : K[X] => if P.Monic ∧ Irreducible P then
    (if P ∣ h then ((Fintype.card K:ℝ) ^ P.natDegree) / ((Fintype.card K:ℝ) ^ P.natDegree - 1)
    else 1 - 1 / ((Fintype.card K:ℝ) ^ P.natDegree - 1)^2) else 1
  have hs : Function.mulSupport f ⊆ primes K := by
    intro P hp
    by_contra hn
    exact hp (ite_eq_right hn)
  change (∏' P : K[X], f P) = _
  rw [← tprod_subtype_eq_of_mulSupport_subset hs, 𝔖_q_eq]
  refine tprod_congr fun P => ?_
  have he : ‖P‖ = (Fintype.card K:ℝ) ^ (P : K[X]).natDegree := by
    change ‖(P : K[X])‖ = _
    rw [norm_eq_pow_natDegree (primes_ne_zero P), Nat.card_eq_fintype_card]
  dsimp only [f]
  rw [ite_eq_left (show (P : K[X]).Monic ∧ Irreducible (P : K[X]) from P.2), he]

end SSTwin
end

noncomputable section
namespace SSTwin
open Polynomial
open scoped Classical

open FqtBezoutUnitsAndProgressionAvgAux FqtAssembly

set_option maxHeartbeats 600000 in
private lemma binary_corr (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hq : 2^19 ≤ Fintype.card K) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (n : ℕ) (h : K[X]), h ≠ 0 → h.natDegree < n →
      |corr n h - sing K h * (Fintype.card K:ℝ)^n| ≤
        B * (Fintype.card K:ℝ) ^ ((1-c) * n) := by
  let q := Fintype.card K
  let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image (fun a =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
  let L := fun f : K[X] =>
    if u : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
      ((Classical.choose u).natDegree : ℝ) else 0
  let S := fun D : K[X] => ∏' p : K[X], if p.Monic ∧ Irreducible p then
    if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
    else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
  obtain ⟨c,B,hc,hB,hbound⟩ := Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts K hq
  refine ⟨c,B,hc,hB,?_⟩
  intro n h hh hlt
  have hs : S h = sing K h := by
    apply tprod_congr
    intro P
    split_ifs
    · have h0 : (q : ℝ) ^ P.natDegree ≠ 0 := by
        have : 0 < q := Fintype.card_pos
        positivity
      rw [show 1 - 1 / (q:ℝ) ^ P.natDegree =
          ((q:ℝ) ^ P.natDegree - 1) / (q:ℝ) ^ P.natDegree by rw [sub_div, div_self h0], inv_div]
    all_goals rfl
  have he (f : K[X]) : L f = Λ f := TwinWindow.wt_eq f
  have hm : M n = mon (F := K) n := by
    simp only [M, mon, low, Finset.image_image, Function.comp_def, Polynomial.C_mul_X_pow_eq_monomial]
  have hb := hbound n (by omega) h hh hlt
  change |(∑ f ∈ M n, L f * L (f+h)) - (q : ℝ)^n * S h| ≤ _ at hb
  rw [hs, mul_comm ((q:ℝ)^n),hm] at hb
  simp_rw [he] at hb
  exact hb

/-- Remove the prime-power weights without choosing constants depending on the shift. -/
theorem binary (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hq : 2^19 ≤ Fintype.card K) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (n : ℕ) (h : K[X]), h ≠ 0 → h.natDegree < n →
      |(n:ℝ)^2 * FqtAssembly.countPairs n h - sing K h * (Fintype.card K:ℝ)^n| ≤
        B * (Fintype.card K:ℝ) ^ ((1-c) * n) := by
  obtain ⟨c,B,hc,hB,hcorr⟩ := binary_corr K hq
  let q : ℝ := Fintype.card K
  have hq1 : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α := K)
  obtain ⟨A,hA,habs⟩ := FqtAssembly.absorb hq1
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : 0 < (2 : ℝ))
  let d := min (1/2/2 : ℝ) c
  refine ⟨d,A+B,lt_min (by norm_num) hc, add_pos hA hB,?_⟩
  intro n h hh hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have le (r : ℝ) (hr : d ≤ r) :
      q ^ ((1-r) * n) ≤ q ^ ((1-d) * (n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hr _) (Nat.cast_nonneg n))
  rw [mul_comm ((n:ℝ)^2), add_mul]
  apply (abs_sub_le _ (corr n h) _).trans
  apply add_le_add
  · refine (FqtAssembly.count_error hn).trans (le_trans ?_ ((habs n).trans
      (mul_le_mul_of_nonneg_left (le _ (min_le_left _ _)) hA.le)))
    change 2 * (n:ℝ)^3 * q^(n/2) ≤ _
    rw [← Real.rpow_natCast q (n/2)]
    have hv : ((n/2 : ℕ) : ℝ) ≤ (n : ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
      exact_mod_cast (show n/2*2 ≤ n by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by decide)) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hq1.le (hv.trans (by linarith))) (by positivity) (by positivity)
  · exact (hcorr n h hh hn).trans (mul_le_mul_of_nonneg_left (le _ (min_le_right _ _)) hB.le)

end SSTwin
end

namespace SSTwin
open Polynomial FqtAssembly
open scoped Classical

theorem char_from_card (p a : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [Fintype F]
    (hc : Fintype.card F = p ^ a) : ringChar F = p := by
  obtain ⟨d, hprime, hd⟩ := FiniteField.card F (ringChar F)
  have dvd : ringChar F ∣ p ^ a := by
    rw [← hc, hd]
    exact dvd_pow_self _ d.property.ne'
  exact (Nat.dvd_prime hp.out).mp (hprime.dvd_of_dvd_pow dvd) |>.resolve_left hprime.ne_one

/-- Uniform absolute error for unweighted counts, before dividing by the main term. -/
theorem allPairs (p a : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [Fintype F]
    (hc : Fintype.card F = p ^ a)
    (hq : 685090 * p ^ 2 < p ^ a ∨ p = 2 ∧ 2^19 ≤ p^a) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n →
      |(n:ℝ)^2 * countPairs n h - sing F h * (Fintype.card F:ℝ)^n| ≤
        B * (Fintype.card F:ℝ) ^ ((1-c) * n) := by
  let : CharP F p := (ringChar.eq_iff).mp (char_from_card p a F hc)
  by_cases hp2 : p = 2
  · subst p
    exact binary F (by rw [hc]; omega)
  · have ho := hp.out.odd_of_ne_two hp2
    have hq' := hq.resolve_right (fun h => hp2 h.1)
    have hlarge : (300 * Real.exp 1 * p : ℝ)^2 < (Fintype.card F : ℝ) := by
      have hx : 300 * Real.exp 1 * p ≤ 825 * (p:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
      calc
        _ ≤ (825*(p:ℝ))^2 := by gcongr
        _ ≤ 685090 * (p:ℝ)^2 := by nlinarith [sq_nonneg (p:ℝ)]
        _ < _ := by rw [hc]; exact_mod_cast hq'
    have hsmall : (3786:ℝ)^2 < Fintype.card F := by
      rw [hc]
      exact_mod_cast TwinWindow.min_card hp.out ho hq'
    obtain ⟨c,B,hc',hB,H⟩ :=
      Conjectures.Goldbach.TgfqtTwins51 F p hp.out ho hlarge hsmall
    refine ⟨c,B,hc',hB,?_⟩
    intro n g hg hn
    rw [← TwinWindow.total_eq, ← TwinWindow.total_set]
    exact H n g hg hn
end SSTwin

noncomputable section
namespace SSTwin
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Fintype K]

open ChowlaAndTwinPrimeOverFqT in
lemma sing_min (hq : 3 ≤ Fintype.card K) {h : K[X]} (hh : h ≠ 0) :
    0 < sing K 1 ∧ sing K 1 ≤ sing K h := by
  rw [sing_eq, sing_eq]
  have hcard : 3 ≤ Nat.card K := by rwa [Nat.card_eq_fintype_card]
  refine ⟨singularSeries_pos_of_three_le_card hcard one_ne_zero, ?_⟩
  have hp (P : primes K) : 2 < ‖P‖ := by
    change (2 : ℝ) < ‖(P : K[X])‖
    rw [norm_eq_pow_natDegree (primes_ne_zero P)]
    have hc : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast hcard
    have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Nat.card K)
      (show 1 ≤ (P : K[X]).natDegree from primes_natDegree_pos P)
    linarith
  have conv (f : K[X]) (hf : f ≠ 0) : HasProd (singularFactor f) (𝔖_q f) :=
    (𝔖_q_multipliable_proof hf).hasProd
  apply le_of_tendsto_of_tendsto (conv 1 one_ne_zero) (conv h hh)
  refine Filter.Eventually.of_forall fun s => Finset.prod_le_prod₀
    (fun P _ => (singularFactor_pos_of_two_lt_norm 1 P (hp P)).le) ?_
  intro P _
  rw [singularFactor_eq_ite, singularFactor_eq_ite]
  have hnd : ¬ (P : K[X]) ∣ 1 := by
    intro hd
    exact P.2.2.not_isUnit (isUnit_of_dvd_one hd)
  rw [ite_eq_right hnd]
  split
  · have ht := hp P
    exact le_trans (sub_le_self _ (by positivity))
      ((one_le_div (by linarith)).mpr (by linarith))
  · exact le_rfl

lemma productAt_eq (h : K[X]) : TwinWindow.singular h = sing K h := by
  symm
  apply TwinWindow.to_singular
  intro P _ _
  have hq : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  dsimp only [TwinWindow.atom]
  split
  · have hdiv (x : ℝ) (hx : 0 < x) : x / (x - 1) = (1 - x⁻¹)⁻¹ := by
      rw [show 1 - x⁻¹ = (x-1)/x by rw [sub_div, div_self hx.ne', one_div], inv_div]
    exact hdiv _ (by positivity)
  · simp [one_div, inv_pow]

/-- The minimum is attained at the constant polynomial 1. -/
theorem singular_min (hq : 3 ≤ Fintype.card K) {h : K[X]} (hh : h ≠ 0) :
    0 < TwinWindow.singular (1 : K[X]) ∧
    TwinWindow.singular (1 : K[X]) ≤ TwinWindow.singular h := by
  rw [productAt_eq, productAt_eq]
  exact sing_min hq hh

/-- A positive lower bound for the singular series preserves uniformity under division. -/
lemma normalize {x q S s c B : ℝ} {n : ℕ} (hq : 0 < q) (hs : 0 < s) (hS : s ≤ S)
    (hB : 0 < B) (hb : |x-S*q^n| ≤ B*q^((1-c)*(n:ℝ))) :
    |x / (q^n*S) - 1| ≤ (B/s) * q ^ (-c * (n:ℝ)) := by
  have hp := hs.trans_le hS
  have hpos : 0 < q^n*S := by positivity
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm (q^n) S]
  apply hb.trans
  rw [show (1-c)*(n:ℝ) = -c*n + (n:ℝ) by ring, Real.rpow_add hq, Real.rpow_natCast]
  calc
    _ = B/s * q^(-c*(n:ℝ)) * (s*q^n) := by field_simp
    _ ≤ _ := by gcongr

end SSTwin
end

namespace SSTwin
open Polynomial
open scoped Classical
variable (p a : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [Fintype F]
    (hc : Fintype.card F = p ^ a)
    (hq : 685090 * p ^ 2 < p ^ a ∨ p = 2 ∧ 2^19 ≤ p^a)

include hc hq in
/-- Both constants are chosen before the degree and the nonzero shift.
In characteristic two the range includes every field of size at least 2^19. -/
theorem uniform_bound :
    let q := (Fintype.card F : ℝ)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n →
      0 < TwinWindow.singular h ∧
      |(n:ℝ)^2 * (TwinWindow.total n h : ℝ) / (q^n * TwinWindow.singular h) - 1| ≤
        C * q ^ (-c * (n:ℝ)) := by
  have h3 : 3 ≤ Fintype.card F := by
    have h2 := Nat.pow_le_pow_left hp.out.two_le 2
    omega
  obtain ⟨c,B,hc',hB,h⟩ := allPairs p a F hc hq
  have hs := (sing_min (K := F) h3 one_ne_zero).1
  refine ⟨c, B/sing F 1, hc', div_pos hB hs, ?_⟩
  intro n g hg hn
  have hmin := (sing_min h3 hg).2
  rw [productAt_eq, TwinWindow.total_eq]
  exact ⟨hs.trans_le hmin, normalize (by positivity) hs hmin hB (h n g hg hn)⟩

open Filter Topology
include hc hq in
/-- Uniform convergence for translates, with the cutoff independent of the shift. -/
theorem uniform_epsilon :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h : F[X], h ≠ 0 → h.natDegree < n →
      |(n:ℝ)^2 * (TwinWindow.total n h : ℝ) /
        ((Fintype.card F:ℝ)^n * TwinWindow.singular h) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨c,C,hc',_,hb⟩ := uniform_bound p a F hc hq
  let q := (Fintype.card F : ℝ)
  have hq1 : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have h0 := zero_lt_one.trans hq1
  have hd : q ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have ht : Tendsto (fun n : ℕ => C * (q ^ (-c)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg h0.le _) hd).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, ?_⟩
  intro n hn g hg hdeg
  refine (hb n g hg hdeg).2.trans ?_
  rw [Real.rpow_mul_natCast h0.le]
  exact (hN n hn).le

include hc hq in
/-- One threshold works for every admissible translation. The witnesses are
coefficient vectors, so the leading coefficient is 1 by construction. -/
theorem eventually_pairs :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h : F[X], h ≠ 0 → h.natDegree < n →
      ∃ v : Fin n → F, Irreducible (TwinWindow.encode n v) ∧
        Irreducible (TwinWindow.encode n v + h) := by
  obtain ⟨N,H⟩ := uniform_epsilon p a F hc hq (1/2) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn h hh hd
  have pos : 0 < TwinWindow.total n h := by
    by_contra! hzero
    have err := H n hn h hh hd
    rw [Nat.eq_zero_of_le_zero hzero] at err
    norm_num at err
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  exact ⟨v,(Finset.mem_filter.mp hv).2⟩

end SSTwin
