# syntax=docker/dockerfile:1
FROM ubuntu:24.04 AS build
ARG DEBIAN_FRONTEND=noninteractive
COPY --from=workload build-packages.txt /tmp/workload-build-packages.txt
RUN apt-get update \
    && apt-get install -y --no-install-recommends build-essential \
    && xargs -r -a /tmp/workload-build-packages.txt \
        apt-get install -y --no-install-recommends \
    && rm -rf /var/lib/apt/lists/*
COPY --from=workload . /src
RUN make -C /src clean && make -C /src install PREFIX=/opt/workload

FROM ubuntu:24.04
ARG DEBIAN_FRONTEND=noninteractive
ARG GIT_SHA=unknown
LABEL org.opencontainers.image.revision="${GIT_SHA}"
LABEL org.opencontainers.image.description="AWS Batch independent shard runner"
COPY --from=workload runtime-packages.txt /tmp/workload-runtime-packages.txt
RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        bash ca-certificates coreutils curl grep gawk gzip make python3 unzip \
    && xargs -r -a /tmp/workload-runtime-packages.txt \
        apt-get install -y --no-install-recommends \
    && rm -rf /var/lib/apt/lists/*
RUN set -eux; \
    curl -fsSL "https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip" -o /tmp/awscliv2.zip; \
    unzip -q /tmp/awscliv2.zip -d /tmp; \
    /tmp/aws/install; \
    rm -rf /tmp/aws /tmp/awscliv2.zip
COPY --from=build /opt/workload /opt/workload
COPY worker.sh verify_run.py /opt/ops/
RUN chmod 0555 /opt/ops/worker.sh /opt/ops/verify_run.py
ENV BUILD_SHA="${GIT_SHA}" PATH="/opt/workload/bin:${PATH}"
# The workload's known-answer check runs in the image that will be published.
RUN --mount=type=bind,from=workload,target=/src,rw \
    make -C /src check PREFIX=/opt/workload
WORKDIR /opt/workload/bin
CMD ["/opt/ops/worker.sh"]
