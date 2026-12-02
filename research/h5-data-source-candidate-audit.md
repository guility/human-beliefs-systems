# Candidate data for H5: public-opinion forecasting

Checked 2 December 2026. This is a source-fit audit, not a final dataset choice, data analysis, or evidence that the model predicts human behavior.

## Leading candidate: GLES Rolling Cross-Section 2025 (ZA10101)

The German Longitudinal Election Study (GESIS) 2025 Rolling Cross-Section is the strongest located candidate for an initial, domain-limited H5 forecast. GESIS describes the RCS as a daily survey design for capturing changes in political attitudes during an election campaign, with a post-election re-interview. The 2025 data were fielded before and after the federal election; each day used a new sample. Version 3.0.0 is available through the GESIS Search and was released on 17 February 2026. GESIS states that weights were added in an earlier update and that version 3.0.0 moved time variables to a separate file, so the analysis must use the matching v3 documentation and join keys ([GLES overview](https://www.gesis.org/en/gles/overview), [v3 release note](https://www.gesis.org/en/gles/news-details/article/aktualisierte-daten-gles-rolling-cross-section-2025-za10101-version-300-ist-verfuegbar), [GESIS data and documentation](https://www.gesis.org/en/gles/data-and-documentation), [GESIS record ZA10101](https://search.gesis.org/research_data/ZA10101)).

The released study is designed to track public-opinion movement; the published questionnaire pre-release includes vote-intention/party-choice items and measures of perceived party preference among family and friends, plus the frequency of political discussion with them. The English pre-release labels these personal-network items `pre079`–`pre082`. These fields could support a predictive comparison between persistence or static baselines and a model using self-reported network composition/discussion. Before analysis, verify the exact items, coding, waves, time fields, and weights against the **v3.0.0** study description, questionnaire, and codebook; the cited item labels below are from the published pre-release questionnaire, not a substitute for the final documentation ([questionnaire pre-release, v0.3](https://www.gesis.org/fileadmin/upload/GLES/Dokumente/ZA10101_fb_en_v0-3_2025-03-10_1.pdf), [v3.0.0 release note](https://www.gesis.org/en/gles/news-details/article/aktualisierte-daten-gles-rolling-cross-section-2025-za10101-version-300-ist-verfuegbar)).

### What H5 could test with this source

- Forecast future response-share vectors for a prespecified party-preference or vote-intention outcome, using chronological rolling-origin splits rather than random respondent splits. Aggregate dates into prespecified windows if daily sample sizes make response-share estimates too noisy.
- Compare against persistence, static individual/network covariates, and a simple social-influence baseline. Report out-of-sample quadratic loss for point forecasts, and use distributional scores and calibration for predictive intervals.
- Treat family/friend party preference as a respondent's report of perceived network position. It is not a directly verified measurement of each contact's private belief, message content, source trust, recipient understanding, or causal social influence.

### Boundaries

This dataset could provide a test of **domain-specific predictive value for German election response shares**. It cannot by itself test the proposed separation of received social-position signals from diagnostic evidence, the causal effect of messages, or a general claim about forecasting arbitrary social masses. One election is one temporal context; it does not establish transfer to another population, issue, or country. The sample design, weights, missingness, daily/weekly effective sample size, and access conditions must be checked in the current GESIS files before committing to an estimand or power/recovery simulation.

## Complementary candidate: LISS attitudes and opinions

The LISS Data Archive provides *Attitudes and opinions — Longitudinal study 12 waves*, collected from September 2019 through February 2020. Its archive description explicitly says it examines political belief systems, perceived societal threat and anxiety, and belief-system stability. The archive lists English codebook and SPSS, Stata, and CSV files ([study page and DOI](https://dataarchive.lissdata.nl/study-units/view/1446), [DOI](https://doi.org/10.57990/99c8-3994)). The LISS *Politics and Values* core study also repeats political attitudes and values across waves ([study page and DOI](https://dataarchive.lissdata.nl/study-units/view/22), [DOI](https://doi.org/10.17026/dans-zms-r5rz)).

LISS is a plausible complementary source for descriptive within-person and response-share dynamics. The archive metadata reviewed here do not establish that the 12-wave belief-system study contains repeated measures of network ties, received messages, or controlled no-exposure/no-retrieval intervals. It therefore cannot, on the present evidence, identify passive endorsement decay or validate H5's proposed social mechanism. These claims require an item-level codebook audit before any data analysis.

## Recommendation for the Wayfinder map

Record GLES RCS 2025 as the leading **candidate** for a retrospective H5 aggregate-forecast benchmark, with the restricted estimand and noncausal interpretation above. Keep the data-source decision open until the v3 item/codebook audit, data-access review, and chronological split/recovery plan are complete. LISS can be considered separately for longitudinal attitude stability; it should not be presented as a substitute for a controlled decay study.
