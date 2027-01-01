---
title: Is this coin fair?
---

# Is this coin fair?

You flip a coin `= flips` times and get `= heads` heads. Is that just luck, or is something wrong with the coin?

```galileo
flips = 100;
heads = 60;
```

## Counting

If the coin is fair, all $2^n$ sequences of $n$ flips are equally likely. The number of sequences with exactly $k$
heads is $\binom{n}{k}$. So the number with at least `= heads` heads is

```galileo
ways = sum(binomial(flips, k), k, heads, flips)
```

Divide by the number of all sequences:

```galileo
chance = ways/2^flips;
once_in = round(1/eval(chance))
```

**A fair coin gives `= heads` or more heads about once in `= once_in` tries.**

## The picture

Each bar is the chance of one number of heads.

```galileo hide
middle = flips/2;
spread = ceil(2*sqrt(flips));
low = floor(max(0, middle - spread));
high = ceil(min(flips, middle + spread));
bars = bar(low:high, eval(table(binomial(flips, k)/2^flips, k, low, high)));
labels(title(bars, "Number of heads with a fair coin"), "heads", "chance")
```

## So is it fair?

The calculation does not decide that for you. It says how surprising the result would be if nothing were wrong. Many
people become suspicious below once in 20. But if you test a hundred fair coins, a few of them will look that odd by luck
alone.

Try `flips = 1000` and `heads = 600`. The share of heads is the same. Is it just as surprising?
