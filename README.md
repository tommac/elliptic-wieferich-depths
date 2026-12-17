# Common elliptic Wieferich depths, the gcd law and its critical moment

**Verification materials for [certXiv.org](https://certxiv.org/)** · Tom Maciejewski

Publication pending.

After removing the depth shared by an entire subgroup, the extra depth of a random spanning tuple follows a greatest-common-divisor law. The full interval of limiting critical moments is proved for arbitrary primitive local linear forms. Realization of that interval by elliptic curves is left open.

FrameLaw proves seven results about determinant divisibility, representatives, coprime products and box counts under explicit local hypotheses. The script checks 2,112 ordered frames, 240 formal depths and 19,176 tests of finite rows against boxes. The geometric reduction, limit laws and critical moment construction are outside Lean.

## Replay

Use Python 3.9 or later with only its standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B check.py
~~~

The Lean 4.35.0 build uses the pinned Mathlib revision. With elan installed and network access for the first dependency download, run

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

[Local axiom audit and kernel replay](lean/verified.log)
