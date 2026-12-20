import UniformTranslations

/-!
# The translation case of the uniform affine question

Research note for L-twin-primes-fqsawin-large-q-uniform-e-zero.
The coefficient vector and Euler product are those of the public SS2022 module.
Only slope one is claimed. The degree obstruction below explains the distinction.
-/

noncomputable section
namespace SSTwin
open Polynomial
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

def affineCount (n : ℕ) (u : Fˣ) (h : F[X]) : ℕ :=
  (Finset.univ.filter (fun v : Fin n → F =>
    Irreducible (TwinWindow.encode n v) ∧
    Irreducible (C (u : F) * TwinWindow.encode n v + h))).card

lemma count_one (n : ℕ) (h : F[X]) : affineCount n 1 h = TwinWindow.total n h := by
  simp [affineCount, TwinWindow.total]

omit [Fintype F] in
/-- The correction polynomial for a nontrivial slope has a nonzero coefficient at n.
It cannot lie in the translation range. -/
theorem nontrivial_slope_degree {n : ℕ} (u : Fˣ) (hu : u ≠ 1) (h : F[X])
    (hd : h - C (1 - (u : F)) * X ^ n ∈ degreeLT F n) : h.natDegree = n := by
  have h0 : 1 - (u : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm fun e => hu (Units.ext e))
  let t : F[X] := C (1 - (u : F)) * X ^ n
  have ht : t.degree = (n : WithBot ℕ) := by
    exact degree_C_mul_X_pow n h0
  have hlt : (h-t).degree < t.degree := by
    rw [ht]
    exact mem_degreeLT.mp hd
  have he := degree_add_eq_right_of_degree_lt hlt
  rw [sub_add_cancel,ht] at he
  exact natDegree_eq_of_degree_eq_some he

/-- In the large field range, one N works for every shift satisfying the
degree condition at slope one. The field characteristic is read from F. -/
theorem slope_one (hq : 685090 * ringChar F ^ 2 < Fintype.card F) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (u : Fˣ) (h : F[X]), u = 1 → h ≠ 0 →
      h - C (1 - (u : F)) * X ^ n ∈ degreeLT F n →
      |(n : ℝ)^2 * (affineCount n u h : ℝ) /
        ((Fintype.card F : ℝ)^n * TwinWindow.singular h) - 1| ≤ ε := by
  obtain ⟨a,hp,ha⟩ := FiniteField.card F (ringChar F)
  let _ : Fact (ringChar F).Prime := ⟨hp⟩
  intro ε hε
  obtain ⟨N,H⟩ := uniform_epsilon (ringChar F) a F ha
    (Or.inl (by rwa [← ha])) ε hε
  refine ⟨N, ?_⟩
  intro n hn u h hu hh hd
  subst u
  simp only [Units.val_one, sub_self, map_zero, zero_mul, sub_zero] at hd
  have hdeg := mem_degreeLT.mp hd
  rw [degree_eq_natDegree hh] at hdeg
  rw [count_one]
  exact H n hn h hh (Nat.cast_lt.mp hdeg)

end SSTwin
end
