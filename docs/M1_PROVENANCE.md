# Mission M1 Upstream Provenance Record

Recorded: 2026-12-07 UTC (Stage 0 pilot for `tammes-17-M1`).

All upstream repositories and Zenodo archives are stored locally inside the gitignored `vendor_upstream/` directory. Unlicensed third-party code (specifically `vendor_upstream/tammes-15/Tammes15/Vendor/EM8/`, which originates from `lukasliehr/Energy-Minimization-8-Points` with no license file) is never copied into tracked files of `yuiseki/TammesContactGraphs`.

## 1. `mt0-svg/tammes-15` (N = 15 proof package)

- **Repository URL**: `https://github.com/mt0-svg/tammes-15.git`
- **Zenodo DOI**: `10.5281/zenodo.23450670` (earlier release DOI cited in README: `10.5281/zenodo.23058956`)
- **Pinned tag / commit SHA**: `v1.4.0`, commit `d7d3d1bd83736fe170a3e1b98ec9f8fb2362c5af`
- **License**: Apache-2.0 (`LICENSE`, `NOTICE`) for the package; `code/impl1/enum/plantri-guide.txt` Apache-2.0 (Brinkmann & McKay, `plantri 5.8`); `Tammes15/Vendor/EM8/` (`lukasliehr/Energy-Minimization-8-Points` at `50d14bc06bd41f61573eb6a36eedb8d00759af8f`) has NO license file and MUST NOT be copied.
- **Parameter file used for controls**: `vendor_upstream/tammes-15/data/params15ft.txt` (`dlo_deg = 53.65785`, `dhi_deg = 56.67160`).

## 2. K. Kępiński `N = 16` proof candidate package

- **Zenodo API / Record ID**: `23312437` (`doi:10.5281/zenodo.23312437`, cited via version-concept DOI `10.5281/zenodo.23312436`)
- **Title / Creator / Date**: *The Tammes problem for sixteen points: a computer-assisted proof candidate*, K. Kępiński (Unsolved Lab), published `2026-10-12`
- **License**: Apache-2.0 (`LICENSE` in unpacked archive; `research/queue/vendor/tammes15` carries vendored Apache-2.0 [T15] tools + `NOTICE.lab`)
- **Downloaded artifacts & exact digests**:
  - `tammes16-paper-draft.pdf` (`147,423` bytes)
    - Zenodo MD5: `6fdee31ffacdd8da3b0f76e97a3ecf48` (verified identical)
    - SHA-256: `b9cbc53513de011022ab033601d98ba19bbd4df0ef747de6faf00dd0f2547755`
  - `tammes16-n16-package-v1.0.zip` (`10,158,446` bytes)
    - Zenodo MD5: `cf3927ae87322e4e85a12138ec2b7785` (verified identical)
    - SHA-256: `7db43beadac86ae89eb47c35821fbd21f7de6b7c6f1e58bdfc80ed98e6c1225e`
- **Parameter file used for controls**: `research/queue/data/tammes16/params16ft.txt` (`dlo_deg = 52.24430`, `dhi_deg = 54.85500`).

## 3. `plantri 5.8` (3-connected planar graph generator)

- **Source URL**: `https://users.cecs.anu.edu.au/~bdm/plantri/plantri58.tar.gz` (Brinkmann & McKay, Apache-2.0)
- **Expected & verified SHA-256** (checked by `code/impl1/enum/build_plantri.sh`):
  `e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8`
- **Output plugin**: `vendor_upstream/tammes-15/code/impl1/enum/plantri_md5.c` (filters `degree[i] <= 5` at output time; Apache-2.0).
