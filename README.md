# Complexity of Polynomial Lyapunov Certificates

Research by LostPatrol. This release contains a research overview and reproducible checks.

This project studies the least degree required for a polynomial Lyapunov certificate and how that degree depends on the dynamics and distance to a stability boundary. Its two main questions are the growth rate near the polynomial Lyapunov threshold of a planar homogeneous cubic family and finite-degree approximation of certificate shapes for homogeneous and switched systems.

## Public finite-degree experiment

For even degree $m$, the experiment bounds $q(63)$ over polynomials $q$ of degree at most $m/2$ subject to $|q(s)| \le (1+s)^m$ on $[0,63]$. The problem comes from a rotationally symmetric weighted polynomial extremum on the sphere. The lower witness is a feasible rational polynomial. The upper witness is a rational interpolation bound.

The checker verifies the saved certificates for degrees 2, 4, 6, 8, 10, 12 and 16 using exact rational arithmetic and polynomial root counts. These are finite-degree results for this specific obstacle. The sharp near-threshold rate and the general degree-compression bounds are pending proof review. The cubic family and its threshold have prior literature. [Planar homogeneous cubic family](https://arxiv.org/abs/2607.16171) · [Polynomial Lyapunov threshold](https://airr.science/papers/ARR-2026-7W8BK4FK779W5ADJ/versions/v2/)

## Reproduce the checks

Use Python 3.13 and SymPy. The checker reads the bundled rational witnesses and requires no optimizer.

```powershell
python -m venv .venv
.venv/Scripts/python.exe -m pip install -r requirements.txt
.venv/Scripts/python.exe -B experiments/weighted-envelope/verify.py
```

## Cite this research artifact

Primary papers and the exact source locations are listed in [SOURCES.md](SOURCES.md). Bibliographic entries are available in [references.bib](references.bib).

Use the versioned GitHub release and [CITATION.cff](CITATION.cff) to identify the exact snapshot. The released files are available under the [MIT License](LICENSE).

## Research commitment

[`research-commitment.sha256`](research-commitment.sha256) contains the SHA-256 digest of a retained private manifest for selected research documents. The manifest records each original file's SHA-256 and relative path, with two spaces as the delimiter and one LF-terminated entry per line. It is encoded in UTF-8 without a byte-order mark. To verify a later disclosure, hash the supplied manifest and compare it to this release, then hash each supplied file and compare it to its manifest entry. A match links the supplied bytes to the digest published with this snapshot. Authorship, validity of proofs and scientific priority require additional evidence.
