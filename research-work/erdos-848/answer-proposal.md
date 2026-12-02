Original question: https://www.erdosproblems.com/848

Task: L-erdos-p848

## Proposed answer or bound

Yes. For every positive integer $N$, the set $R_N=\{n\in\{1,\ldots,N\}: n\equiv 7\pmod{25}\}$ attains the maximum. Its size is $\lfloor (N+18)/25\rfloor$, obtained by counting $7,32,57,\ldots$ up to $N$. The condition on $ab+1$ includes pairs with $a=b$.

## Precise target, including all hypotheses and quantifiers

The following closed proposition includes both admissibility of the proposed set and the upper bound for every admissible set. It also covers $N=0$, when the interval is empty.

```lean
∀ N : ℕ,
  let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
  (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card
```

## How the target answers the original question

For any $a,b\in R_N$, we have $ab+1\equiv 7^2+1\equiv 0\pmod{25}$. Thus $5^2$ divides $ab+1$, so $R_N$ is admissible. The second conjunct bounds the size of every admissible set by the size of this particular set. Together they give the requested maximum.

For the upper bound I rely on the public proof by **Alex Chengyu Li**. The theorem `Erdos848.PaperGeneratedCertificateProvider.all_N` in Li's public proof package applies to every $N$. **Paul J. Lee** independently compiled a separately written version of the inequality using Mathlib's `Squarefree`, including the diagonal pairs. His published log reports `final_exit=0` for that check on Lean `v4.30.0-rc2`. [Li's proof package at the reviewed revision](https://github.com/crabsatellite/erdos-848-squarefree-product/tree/011a0d98f54fb31953a8f0896b4555a70ae56b83) · [Lee's statement check](https://github.com/Paulee314/erdos848/blob/f6f65081210e2de072d7a33fe6ece9b702eca285/li-replay/check_all_N.lean) · [Lee's verification log](https://github.com/Paulee314/erdos848/blob/f6f65081210e2de072d7a33fe6ece9b702eca285/li-replay/final_check.log)

I am submitting this statement for maintainer review, with Codex assisting in the preparation. On the desk's Lean 4.36.0 toolchain I checked the residue-class construction and the implication from the cited upper bound to the proposed target. Replaying the upper-bound proof in the desk environment remains a separate step.
